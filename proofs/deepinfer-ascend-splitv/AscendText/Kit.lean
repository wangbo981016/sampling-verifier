/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import Tools.Decode.Command

/-!
# Ascend-Native Split-V DeepInfer — Dual-Track Lachesis 4.37 PTX & TTIR Kit

Shared vocabulary for the dual-track formal verification of the 10-kernel /
13-variant Ascend-native Split-V DeepInfer Triton pipeline (`V = 163840`,
`CHUNK_V = 16384`, `S = 10` splits, `G = 2048` groups, `SLOTS = 128`,
`NORM_BLOCK = 8192`, `BLOCK_V = 4096`, `K_FAST = 1024`):

* **Track 1 (B300 Triton PTX via Lachesis 4.37)**: `AscendTritonABI`
  (`sm_103a`, `.reqntid (32, 1, 1)`, `peers = false`, `paired = false`),
  `Hygienic` (`unfused = 0`, `guardedUni = 0` directly on raw Triton PTX
  compiled with `enable_fp_fusion=False, num_warps=1`), zero atomics of ANY
  kind (`isAnyAtom = []`), zero grid/cluster sync, zero `div.approx`/`rcp.approx`,
  zero `approx` of any kind on `08s/08v/09s/09v`, closed CFG, global-store and
  immediate witnesses, and exact 32/64-bit Lachesis `alu` word lemmas.
* **Track 2 (Real H910C `.ttir` via Pure-Kernel Linear Byte Scanner)**:
  `scanTTIR` traverses `s.toByteArray.data.toList` in one structural `O(n)`
  pass (zero `partial`, zero `extern`, kernel-reducible in both `lean` and
  `leanchecker -v`), accompanied by inductive soundness theorems
  `scanTTIR_no_getNumPrograms` and `scanTTIR_no_atomic` proving universal
  byte-level absence of `tt.get_num_programs` and `tt.atomic` anywhere in the
  verbatim H910C `.ttir` artifact.
-/

namespace AscendSplitV
open Lachesis Lachesis.Front

abbrev Op := Guard Reg × Instr Reg
abbrev Bank := Reg → Nat
abbrev Memory := Nat → Nat

/-- Static Ascend Split-V geometry constants (`V = 163840`, `S = 10`, `G = 2048`). -/
def vocabSize : Nat := 163840
def chunkWidth : Nat := 16384
def numSplits : Nat := 10
def numGroups : Nat := 2048
def numSlots : Nat := 128
def normBlock : Nat := 8192
def blockV : Nat := 4096
def kFast : Nat := 1024
def rowBytes : Nat := 655360

/-! ## Track 1: Lachesis 4.37 B300 Triton PTX Predicates & Word Lemmas -/

/-- Frontend hygiene required by `KernelClaim`: zero unmarked float rounding
and zero guarded uniform-register writes. -/
def Hygienic (d : KDecoded) : Prop := d.warned.unfused = 0 ∧ d.warned.guardedUni = 0

/-- Ascend-native Triton B300 ABI (`enable_fp_fusion=False, num_warps=1`):
`sm_103a`, `.reqntid 32, 1, 1` (single warp), pure single-CTA. -/
def AscendTritonABI (d : KDecoded) : Prop :=
  d.target = .a 103 ∧ d.dirs = [.reqntid (32, 1, 1)] ∧ d.peers = false ∧ d.paired = false

/-- Decoded PTX kernel certificate matching `KernelClaim` hygiene and `AscendTritonABI`. -/
structure Certified (text : String) (d : KDecoded) : Prop where
  decoded : decodeKernelText text = .ok d
  hygienic : Hygienic d
  abi : AscendTritonABI d

theorem claim_hygiene {txt : String} {d : KDecoded} (c : Certified txt d) :
    ∃ z, decodeKernelText txt = .ok z ∧ z.warned.unfused = 0 ∧ z.warned.guardedUni = 0 :=
  ⟨d, c.decoded, c.hygienic⟩

/-- True for any atomic or reduction instruction (global, generic, or shared). -/
def isAnyAtom : Op → Bool
  | (_, .atom ..) | (_, .red ..) | (_, .redAsync ..) | (_, .casSpin ..) => true
  | _ => false

/-- True for any grid/cluster synchronization, cooperative-launch, spin-wait,
mbarrier wait-loop, fence, multimem, or peer-address-map instruction. -/
def isGridOrClusterSync : Op → Bool
  | (_, .cluArrive ..) | (_, .cluWait) | (_, .launchDependents)
  | (_, .clcQuery ..) | (_, .spin ..) | (_, .casSpin ..)
  | (_, .arrive ..) | (_, .waitLoop ..) | (_, .fence ..)
  | (_, .multimem ..) | (_, .mapa ..) => true
  | _ => false

/-- True for fast-approximate division (`div.approx`, encoded as `.div false`) or
reciprocal (`rcp.approx`), distinguishing full-range `div.full` (`.div true`,
bounded by Lachesis `Float.Holds (.div true)`). -/
def isDivOrRcpApprox : Op → Bool
  | (_, .approx (.div false) _ _ _) | (_, .approx .rcp _ _ _) => true
  | _ => false

/-- True for any `approx` instruction (`ex2.approx`, `lg2.approx`, `div.approx`, `rcp.approx`, ...). -/
def isAnyApprox : Op → Bool
  | (_, .approx ..) => true
  | _ => false

/-- True iff branch target (if any) stays strictly within `[0, n)`. -/
def branchTargetInBounds (n : Nat) : Op → Bool
  | (_, .bra pc) => decide (pc < n)
  | (_, .brx _ pcs) => pcs.all (fun pc => decide (pc < n))
  | _ => true

/-- Mandatory opcode-hygiene check across ALL 13 Ascend Split-V kernels:
ZERO atomics of ANY kind, ZERO grid/cluster sync, ZERO `div.approx`/`rcp.approx`,
and closed CFG (`bra < N`). -/
def isCleanNoAtomOp (N : Nat) (op : Op) : Bool :=
  !isAnyAtom op &&
  !isGridOrClusterSync op &&
  !isDivOrRcpApprox op &&
  branchTargetInBounds N op

/-- Strongest predicate for `sum_groups` (`08s/08v`) and `draw_or_verify` (`09s/09v`):
ZERO atomics AND ZERO `approx` instructions of any kind. -/
def isCleanDrawOp (N : Nat) (op : Op) : Bool :=
  !isAnyAtom op &&
  !isGridOrClusterSync op &&
  !isAnyApprox op &&
  branchTargetInBounds N op

/-- True for a global memory store instruction. -/
def isGlobalStore : Op → Bool
  | (_, .st _ (.sp .global) _ _ _) => true
  | _ => false

/-- True for a global memory load instruction. -/
def isGlobalLoad : Op → Bool
  | (_, .ld _ (.sp .global) _ _ _) => true
  | _ => false

/-- True for a 64-bit integer ALU offset/conversion instruction. -/
def is64BitAlu : Op → Bool
  | (_, .alu (.add 64) _ _) => true
  | (_, .alu (.mulLo 64) _ _) => true
  | (_, .alu (.cvt 64 _ _) _ _) => true
  | _ => false

/-- True when a source operand carries exact integer immediate `v`. -/
def srcHasImm (v : Nat) : Src Reg → Bool
  | .imm n => decide (n = v)
  | _ => false

/-- True when an ALU instruction uses immediate `v`. -/
def hasImm (v : Nat) : Op → Bool
  | (_, .alu _ _ srcs) => srcs.any (srcHasImm v)
  | _ => false

def matchingPCs (p : Op → Bool) (body : List Op) : List Nat :=
  (body.zipIdx.filter (fun x => p x.1)).map Prod.snd

theorem matchingPCs_eq_nil_of_all_false {p : Op → Bool} {body : List Op}
    (h : body.all (fun op => !p op) = true) :
    matchingPCs p body = [] := by
  unfold matchingPCs
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx
  have h1 := List.mem_zipIdx hx
  have hmem : x.1 ∈ body := by
    have hlt : x.2 < body.length := by omega
    have h2 : x.1 = body[x.2]'hlt := by simpa [hlt] using h1.2
    rw [h2]
    exact List.getElem_mem hlt
  have hall := List.all_eq_true.mp h x.1 hmem
  simpa using hall

theorem isCleanNoAtomOp_of_draw {N : Nat} {op : Op}
    (h : isCleanDrawOp N op = true) : isCleanNoAtomOp N op = true := by
  unfold isCleanDrawOp at h
  unfold isCleanNoAtomOp
  cases op with
  | mk g ins =>
    cases ins <;> simp_all [isAnyApprox, isDivOrRcpApprox]

theorem clean_noAtom_unpack (d : KDecoded)
    (h : d.body.all (isCleanNoAtomOp d.body.length) = true) :
    matchingPCs isAnyAtom d.body = [] ∧
    matchingPCs isGridOrClusterSync d.body = [] ∧
    matchingPCs isDivOrRcpApprox d.body = [] ∧
    d.body.all (branchTargetInBounds d.body.length) = true := by
  have ha : ∀ op ∈ d.body, isCleanNoAtomOp d.body.length op = true := List.all_eq_true.mp h
  refine ⟨matchingPCs_eq_nil_of_all_false ?_,
    matchingPCs_eq_nil_of_all_false ?_,
    matchingPCs_eq_nil_of_all_false ?_,
    List.all_eq_true.mpr ?_⟩
  · exact List.all_eq_true.mpr fun op hop => by
      have h1 := ha op hop; unfold isCleanNoAtomOp at h1; simp_all
  · exact List.all_eq_true.mpr fun op hop => by
      have h1 := ha op hop; unfold isCleanNoAtomOp at h1; simp_all
  · exact List.all_eq_true.mpr fun op hop => by
      have h1 := ha op hop; unfold isCleanNoAtomOp at h1; simp_all
  · intro op hop
    have h1 := ha op hop; unfold isCleanNoAtomOp at h1; simp_all

theorem draw_clean_unpack (d : KDecoded)
    (h : d.body.all (isCleanDrawOp d.body.length) = true) :
    matchingPCs isAnyAtom d.body = [] ∧
    matchingPCs isGridOrClusterSync d.body = [] ∧
    matchingPCs isAnyApprox d.body = [] ∧
    d.body.all (branchTargetInBounds d.body.length) = true := by
  have ha : ∀ op ∈ d.body, isCleanDrawOp d.body.length op = true := List.all_eq_true.mp h
  refine ⟨matchingPCs_eq_nil_of_all_false ?_,
    matchingPCs_eq_nil_of_all_false ?_,
    matchingPCs_eq_nil_of_all_false ?_,
    List.all_eq_true.mpr ?_⟩
  · exact List.all_eq_true.mpr fun op hop => by
      have h1 := ha op hop; unfold isCleanDrawOp at h1; simp_all
  · exact List.all_eq_true.mpr fun op hop => by
      have h1 := ha op hop; unfold isCleanDrawOp at h1; simp_all
  · exact List.all_eq_true.mpr fun op hop => by
      have h1 := ha op hop; unfold isCleanDrawOp at h1; simp_all
  · intro op hop
    have h1 := ha op hop; unfold isCleanDrawOp at h1; simp_all

/-! ### Exact Lachesis 32/64-Bit Word-Arithmetic Lemmas -/

def alu := AluOp.apply

theorem add_lt {w x y : Nat} (h : x + y < 2 ^ w) : alu (.add w) [x, y] = x + y :=
  Nat.mod_eq_of_lt h

theorem mulLo_lt {w x y : Nat} (h : x * y < 2 ^ w) : alu (.mulLo w) [x, y] = x * y :=
  Nat.mod_eq_of_lt h

theorem cvt_wide {x : Nat} (h : x < 2 ^ 32) : alu (.cvt 64 32 false) [x] = x := by
  simp only [alu, AluOp.apply, Bool.false_eq_true, ite_false]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem cvt_signed_nonneg {x : Nat} (h : x < 2 ^ 31) : alu (.cvt 64 32 true) [x] = x := by
  simp only [alu, AluOp.apply, ite_true, toInt, ofInt]
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left h]
  have hx : (x : Int) < 2 ^ 64 := by omega
  rw [Int.emod_eq_of_lt (by omega) hx, Int.toNat_natCast]

theorem shr32_exact {x k : Nat} (hx : x < 2 ^ 32) (hk : k < 32) :
    alu (.shr 32 false) [x, k] = x / 2 ^ k := by
  simp only [alu, AluOp.apply, Bool.false_eq_true, ite_false]
  have hmin : (k % 2 ^ 32).min 32 = k := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left (by omega)
  rw [Nat.mod_eq_of_lt hx, hmin, Nat.shiftRight_eq_div_pow]

theorem and32_mask_exact {x k : Nat} (hk : k ≤ 32) :
    alu (.and 32) [x, 2 ^ k - 1] = x % 2 ^ k := by
  change (x &&& (2 ^ k - 1)) % 2 ^ 32 = x % 2 ^ k
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hpow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt x hpos) hpow)

theorem shl32_exact {x k : Nat} (hk : k < 32) (hfit : x * 2 ^ k < 2 ^ 32) :
    alu (.shl 32) [x, k] = x * 2 ^ k := by
  change (x <<< (k % 2 ^ 32).min 32) % 2 ^ 32 = x * 2 ^ k
  have hmin : (k % 2 ^ 32).min 32 = k := by
    rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left (by omega)
  rw [hmin, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hfit]

theorem min32_unsigned {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    alu (.min 32 false) [x, y] = min x y := by
  unfold alu AluOp.apply Cmp.on Cmp.test
  simp only [Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    decide_eq_true_eq, Nat.min_def]
  split <;> split <;> omega

/-! ## Track 2: Pure-Kernel Linear Byte Scanner for Real H910C `.ttir` Artifacts -/

/-- Exact byte-level static structure summary of a sanitized H910C `.ttir` file. -/
structure TTIRStats where
  bytes : Nat
  nprog : Nat
  pid : Nat
  atom : Nat
  stores : Nat
  loads : Nat
  i64s : Nat
  c16384 : Nat
  c2147483647 : Nat
  c65535 : Nat
  c65536 : Nat
  c1023 : Nat
  c2047 : Nat
  deriving DecidableEq, Repr

/-- ASCII byte pattern for `"tt.get_num_programs"`. -/
def patGetNumPrograms : List Nat :=
  [116, 116, 46, 103, 101, 116, 95, 110, 117, 109, 95, 112, 114, 111, 103, 114, 97, 109, 115]

/-- ASCII byte pattern for `"tt.atomic"` (matches `tt.atomic_rmw`, `tt.atomic_cas`, etc.). -/
def patAtomic : List Nat :=
  [116, 116, 46, 97, 116, 111, 109, 105, 99]

def tailGetNumPrograms : List Nat :=
  [103, 101, 116, 95, 110, 117, 109, 95, 112, 114, 111, 103, 114, 97, 109, 115]

def tailGetProgramId : List Nat :=
  [103, 101, 116, 95, 112, 114, 111, 103, 114, 97, 109, 95, 105, 100]

def tailAtomic : List Nat :=
  [97, 116, 111, 109, 105, 99]

def tailStore : List Nat :=
  [115, 116, 111, 114, 101]

def tailLoad : List Nat :=
  [108, 111, 97, 100]

/-- Pure prefix match of a `List Nat` ASCII pattern against a `List UInt8` byte stream. -/
def mBytes : List Nat → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs => if b.toNat == p then mBytes ps bs else false

/-- Single-byte step of the `O(n)` `.ttir` scanner (zero allocation on non-trigger bytes). -/
def scanTTIRStep (b : UInt8) (rest : List UInt8) (st : TTIRStats) : TTIRStats :=
  match b.toNat with
  | 116 =>
    match rest with
    | b1 :: b2 :: rest2 =>
      if b1.toNat == 116 && b2.toNat == 46 then
        if mBytes tailGetNumPrograms rest2 then { st with nprog := st.nprog + 1 }
        else if mBytes tailGetProgramId rest2 then { st with pid := st.pid + 1 }
        else if mBytes tailAtomic rest2 then { st with atom := st.atom + 1 }
        else if mBytes tailStore rest2 then { st with stores := st.stores + 1 }
        else if mBytes tailLoad rest2 then { st with loads := st.loads + 1 }
        else st
      else st
    | _ => st
  | 105 =>
    if mBytes [54, 52] rest then { st with i64s := st.i64s + 1 } else st
  | 49 =>
    if mBytes [54, 51, 56, 52] rest then { st with c16384 := st.c16384 + 1 }
    else if mBytes [48, 50, 51] rest then { st with c1023 := st.c1023 + 1 }
    else st
  | 50 =>
    if mBytes [49, 52, 55, 52, 56, 51, 54, 52, 55] rest then { st with c2147483647 := st.c2147483647 + 1 }
    else if mBytes [48, 52, 55] rest then { st with c2047 := st.c2047 + 1 }
    else st
  | 54 =>
    if mBytes [53, 53, 51, 53] rest then { st with c65535 := st.c65535 + 1 }
    else if mBytes [53, 53, 51, 54] rest then { st with c65536 := st.c65536 + 1 }
    else st
  | _ => st

/-- Single-pass `O(n)` kernel-reducible scanner over a `.ttir` UTF-8 byte list. -/
def scanTTIRBytes : List UInt8 → TTIRStats → TTIRStats
  | [], st => st
  | b :: rest, st => scanTTIRBytes rest (scanTTIRStep b rest st)

def scanTTIR (s : String) : TTIRStats :=
  scanTTIRBytes s.toByteArray.data.toList ⟨s.utf8ByteSize, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def hasSubBytes (pat : List Nat) : List UInt8 → Bool
  | [] => pat.isEmpty
  | bs@(_ :: rest) => if mBytes pat bs then true else hasSubBytes pat rest

/-- Checks that `pat` occurs within the first `n` bytes of `s` (used for the
`tt.func public @_ascend_*_kernel` header signature). -/
def hasSubInHead (n : Nat) (s pat : String) : Bool :=
  hasSubBytes (pat.toByteArray.data.toList.map UInt8.toNat) (s.toByteArray.data.toList.take n)

/-! ### Inductive Soundness of `scanTTIR`: Counter Zero Implies Universal Byte-Level Absence -/

theorem mBytes_of_append : ∀ (pat : List Nat) (bs : List UInt8) (sfx : List Nat),
    bs.map UInt8.toNat = pat ++ sfx → mBytes pat bs = true
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | p :: ps, b :: bs, sfx, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨hb, htail⟩
    simp only [mBytes, hb, beq_self_eq_true, ↓reduceIte]
    exact mBytes_of_append ps bs sfx htail

private theorem scanTTIRStep_nprog_mono (b : UInt8) (rest : List UInt8) (st : TTIRStats) :
    st.nprog ≤ (scanTTIRStep b rest st).nprog := by
  unfold scanTTIRStep
  split
  · split
    · split
      · split
        · exact Nat.le_succ _
        · split
          · exact Nat.le_refl _
          · split
            · exact Nat.le_refl _
            · split
              · exact Nat.le_refl _
              · split <;> exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · split <;> exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem scanTTIRStep_atom_mono (b : UInt8) (rest : List UInt8) (st : TTIRStats) :
    st.atom ≤ (scanTTIRStep b rest st).atom := by
  unfold scanTTIRStep
  split
  · split
    · split
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · split
            · exact Nat.le_succ _
            · split
              · exact Nat.le_refl _
              · split <;> exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · split <;> exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem scanTTIRBytes_nprog_mono : ∀ (bs : List UInt8) (st : TTIRStats),
    st.nprog ≤ (scanTTIRBytes bs st).nprog
  | [], _ => Nat.le_refl _
  | b :: rest, st =>
    Nat.le_trans (scanTTIRStep_nprog_mono b rest st)
      (scanTTIRBytes_nprog_mono rest (scanTTIRStep b rest st))

private theorem scanTTIRBytes_atom_mono : ∀ (bs : List UInt8) (st : TTIRStats),
    st.atom ≤ (scanTTIRBytes bs st).atom
  | [], _ => Nat.le_refl _
  | b :: rest, st =>
    Nat.le_trans (scanTTIRStep_atom_mono b rest st)
      (scanTTIRBytes_atom_mono rest (scanTTIRStep b rest st))

private theorem scanTTIRBytes_no_nprog_aux :
    ∀ (pfx : List Nat) (bs : List UInt8) (st : TTIRStats) (sfx : List Nat),
      (scanTTIRBytes bs st).nprog = 0 →
      bs.map UInt8.toNat ≠ pfx ++ patGetNumPrograms ++ sfx
  | [], bs, st, sfx, h0, heq => by
    simp only [List.nil_append, patGetNumPrograms] at heq
    match bs with
    | b0 :: b1 :: b2 :: rest2 =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨hb0, hb1, hb2, hrest⟩
      have hm : mBytes tailGetNumPrograms rest2 = true :=
        mBytes_of_append tailGetNumPrograms rest2 sfx hrest
      have hstep : (scanTTIRStep b0 (b1 :: b2 :: rest2) st).nprog = st.nprog + 1 := by
        unfold scanTTIRStep
        simp only [hb0, hb1, hb2, beq_self_eq_true, Bool.and_self, ↓reduceIte, hm]
      have hge := scanTTIRBytes_nprog_mono (b1 :: b2 :: rest2) (scanTTIRStep b0 (b1 :: b2 :: rest2) st)
      rw [hstep] at hge
      change (scanTTIRBytes (b1 :: b2 :: rest2) (scanTTIRStep b0 (b1 :: b2 :: rest2) st)).nprog = 0 at h0
      omega
    | [] | [_] | [_, _] => simp at heq
  | _ :: _, [], _, _, _, heq => by simp at heq
  | _ :: xs, b :: rest, st, sfx, h0, heq => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
    exact scanTTIRBytes_no_nprog_aux xs rest (scanTTIRStep b rest st) sfx h0 heq.2

private theorem scanTTIRBytes_no_atom_aux :
    ∀ (pfx : List Nat) (bs : List UInt8) (st : TTIRStats) (sfx : List Nat),
      (scanTTIRBytes bs st).atom = 0 →
      bs.map UInt8.toNat ≠ pfx ++ patAtomic ++ sfx
  | [], bs, st, sfx, h0, heq => by
    simp only [List.nil_append, patAtomic] at heq
    match bs with
    | b0 :: b1 :: b2 :: b3 :: rest3 =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨hb0, hb1, hb2, hb3, hrest⟩
      have hmAt : mBytes tailAtomic (b3 :: rest3) = true := by
        apply mBytes_of_append tailAtomic (b3 :: rest3) sfx
        simp only [List.map_cons, tailAtomic, List.cons_append, hb3, hrest]
      have hmNp : mBytes tailGetNumPrograms (b3 :: rest3) = false := by
        simp [mBytes, tailGetNumPrograms, hb3]
      have hmPi : mBytes tailGetProgramId (b3 :: rest3) = false := by
        simp [mBytes, tailGetProgramId, hb3]
      have hstep : (scanTTIRStep b0 (b1 :: b2 :: b3 :: rest3) st).atom = st.atom + 1 := by
        unfold scanTTIRStep
        simp only [hb0, hb1, hb2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          hmNp, hmPi, Bool.false_eq_true, hmAt]
      have hge := scanTTIRBytes_atom_mono (b1 :: b2 :: b3 :: rest3)
        (scanTTIRStep b0 (b1 :: b2 :: b3 :: rest3) st)
      rw [hstep] at hge
      change (scanTTIRBytes (b1 :: b2 :: b3 :: rest3)
        (scanTTIRStep b0 (b1 :: b2 :: b3 :: rest3) st)).atom = 0 at h0
      omega
    | [] | [_] | [_, _] | [_, _, _] => simp at heq
  | _ :: _, [], _, _, _, heq => by simp at heq
  | _ :: xs, b :: rest, st, sfx, h0, heq => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
    exact scanTTIRBytes_no_atom_aux xs rest (scanTTIRStep b rest st) sfx h0 heq.2

/-- **Universal Byte-Level Absence of `tt.get_num_programs`**:
Whenever `(scanTTIR s).nprog = 0`, the byte sequence `"tt.get_num_programs"` cannot
occur at any offset inside `s`. -/
theorem scanTTIR_no_getNumPrograms {s : String} (h : (scanTTIR s).nprog = 0) :
    ∀ pfx sfx : List Nat,
      s.toByteArray.data.toList.map UInt8.toNat ≠ pfx ++ patGetNumPrograms ++ sfx :=
  fun pfx sfx => scanTTIRBytes_no_nprog_aux pfx s.toByteArray.data.toList _ sfx h

/-- **Universal Byte-Level Absence of `tt.atomic*`**:
Whenever `(scanTTIR s).atom = 0`, the byte sequence `"tt.atomic"` (covering
`tt.atomic_rmw`, `tt.atomic_cas`, etc.) cannot occur at any offset inside `s`. -/
theorem scanTTIR_no_atomic {s : String} (h : (scanTTIR s).atom = 0) :
    ∀ pfx sfx : List Nat,
      s.toByteArray.data.toList.map UInt8.toNat ≠ pfx ++ patAtomic ++ sfx :=
  fun pfx sfx => scanTTIRBytes_no_atom_aux pfx s.toByteArray.data.toList _ sfx h

/-- Machine-checked Track-2 certificate for a real H910C `.ttir` artifact. -/
structure TTIRCertified (text : String) (funcSig : String) (st : TTIRStats) : Prop where
  stats_eq : scanTTIR text = st
  no_nprog_count : st.nprog = 0
  no_atom_count : st.atom = 0
  has_pid : 0 < st.pid
  has_i64 : 0 < st.i64s
  has_stores : 0 < st.stores
  has_func_sig : hasSubInHead 1200 text funcSig = true
  no_getNumPrograms : ∀ pfx sfx : List Nat,
    text.toByteArray.data.toList.map UInt8.toNat ≠ pfx ++ patGetNumPrograms ++ sfx
  no_atomic : ∀ pfx sfx : List Nat,
    text.toByteArray.data.toList.map UInt8.toNat ≠ pfx ++ patAtomic ++ sfx

theorem mkTTIRCertified {text funcSig : String} {st : TTIRStats}
    (hs : scanTTIR text = st) (hnp : st.nprog = 0) (hat : st.atom = 0)
    (hpi : 0 < st.pid) (hi6 : 0 < st.i64s) (hst : 0 < st.stores)
    (hfn : hasSubInHead 1200 text funcSig = true) :
    TTIRCertified text funcSig st :=
  ⟨hs, hnp, hat, hpi, hi6, hst, hfn,
    scanTTIR_no_getNumPrograms (hs.symm ▸ hnp),
    scanTTIR_no_atomic (hs.symm ▸ hat)⟩

end AscendSplitV
