module

public import Sampling.EndToEnd

@[expose] public section

/-! Generic integer arithmetic, overflow, modular-rejection, and RNG-domain
invariants shared across fixed-point sampling and speculative verification
implementations. -/
namespace Sampling.IntegerBounds
open Finset Sampling.EndToEnd Sampling.Quantization Sampling.TwoLevel

/-! ### Fixed-Point Weight Cap & Filter Predicates -/

def scale : Nat := 2147483648
def cap (w : Nat) : Nat := min w (scale - 1)
def topBudget (raw : Nat) : Nat := raw + 1
def topK (k prefixLength : Nat) : Nat := min k prefixLength

theorem clip_invariant (raw : Nat) : cap (min raw scale) = cap raw := by
  unfold cap scale
  omega

theorem zero_iff (raw : Nat) : cap raw = 0 ↔ raw = 0 := by
  unfold cap scale
  omega

theorem unsaturated_histogram : cap scale ≠ scale := by decide

theorem crossing (floorP before after : Nat) :
    (before < topBudget floorP ∧ topBudget floorP ≤ after) ↔
      (before ≤ floorP ∧ floorP < after) := by
  unfold topBudget
  omega

theorem filter_intersection (i k m before quota : Nat) :
    i < topK (min k m) (before + quota) ↔
      i < k ∧ i < m ∧ i < before + quota := by
  unfold topK
  omega

theorem skip_p (k topUpper mass floorP : Nat)
    (bound : mass ≤ topUpper * k) (skip : topUpper * k < topBudget floorP) :
    mass < topBudget floorP :=
  Nat.lt_of_le_of_lt bound skip

/-! ### Exact Rejection-Modulo Draw Uniformity -/

/-- Largest multiple of `m` not exceeding `maximum`: `(maximum / m) * m`.
Covers both `maximum = 2^32 - 1` (exact 32-bit unsigned range) and `2^32` or `2^64 - 1`. -/
def cutoff (maximum m : Nat) : Nat := maximum / m * m

theorem cutoff_eq_sub_mod (maximum m : Nat) :
    cutoff maximum m = maximum - maximum % m := by
  unfold cutoff
  have h := Nat.div_add_mod maximum m
  rw [Nat.mul_comm] at h
  omega

theorem block_iff (maximum m j y : Nat) (_hm : 0 < m) (hy : y < m) :
    j * m + y < cutoff maximum m ↔ j < maximum / m := by
  unfold cutoff
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro bad
    have h' := Nat.mul_le_mul_right m (show maximum / m ≤ j by omega)
    omega
  · intro h
    have h' := Nat.mul_le_mul_right m (show j + 1 ≤ maximum / m by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    omega

theorem residue (maximum m x y : Nat) (hm : 0 < m) (hy : y < m) :
    (x < cutoff maximum m ∧ x % m = y) ↔
      ∃ j < maximum / m, x = j * m + y := by
  constructor
  · rintro ⟨hlt, rfl⟩
    have e : x = x / m * m + x % m := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact (Nat.mod_add_div x m).symm
    exact ⟨x / m, (block_iff maximum m (x / m) (x % m) hm hy).mp (by rwa [← e]), e⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(block_iff maximum m j y hm hy).mpr hj, by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]⟩

theorem positive_cut (maximum m : Nat) (low : 0 < m) (high : m ≤ maximum) :
    0 < cutoff maximum m ∧ cutoff maximum m ≤ maximum := by
  unfold cutoff
  exact ⟨Nat.mul_pos (Nat.div_pos high low) low, Nat.div_mul_le_self maximum m⟩

/-- Exact preimage multiplicity of modular reduction `x ↦ x % Z` on `[0, cutoff M Z)`
for any `0 < Z` (uniformly covering `M = 2^32 - 1`, `M = 2^32`, and `M = 2^64 - 1`). -/
theorem occurrences_mod_cutoff (g : Nat → Option Nat) (M Z id : Nat)
    (hpos : 0 < Z) :
    occurrences (fun x => g (x % Z)) (cutoff M Z) id = (M / Z) * occurrences g Z id := by
  unfold occurrences
  let q := M / Z
  let S := (Finset.range Z).filter fun r => g r = some id
  let T := (Finset.range (cutoff M Z)).filter fun x => g (x % Z) = some id
  change T.card = q * S.card
  have hbij : T.card = (Finset.range q ×ˢ S).card := by
    refine Finset.card_bij (fun x _ => (x / Z, x % Z)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxlt, hxg⟩ := Finset.mem_filter.mp hx
      have hxlt' : x < cutoff M Z := Finset.mem_range.mp hxlt
      have hr : x % Z < Z := Nat.mod_lt x hpos
      have hq : x / Z < q := by
        obtain ⟨j, hj, heq⟩ := (residue M Z x (x % Z) hpos hr).mp ⟨hxlt', rfl⟩
        have hdiv : x / Z = j := by
          rw [heq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt hr, Nat.zero_add]
        rw [hdiv]
        exact hj
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hxg⟩⟩
    · intro x _ y _ hxy
      have hd : x / Z = y / Z := (Prod.mk.inj hxy).1
      have hm : x % Z = y % Z := (Prod.mk.inj hxy).2
      rw [← Nat.div_add_mod x Z, ← Nat.div_add_mod y Z, hd, hm]
    · intro p hp
      obtain ⟨hj, hrS⟩ := Finset.mem_product.mp hp
      obtain ⟨hr, hgr⟩ := Finset.mem_filter.mp hrS
      have hj' : p.1 < q := Finset.mem_range.mp hj
      have hr' : p.2 < Z := Finset.mem_range.mp hr
      let x := p.1 * Z + p.2
      have hx_res := (residue M Z x p.2 hpos hr').mpr ⟨p.1, hj', rfl⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_res.1, ?_⟩, ?_⟩
      · rw [hx_res.2]; exact hgr
      · apply Prod.ext
        · change (p.1 * Z + p.2) / Z = p.1
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt hr', Nat.zero_add]
        · exact hx_res.2
  rw [hbij, Finset.card_product, Finset.card_range]

/-- Modular rejection (`x ∈ [0, cutoff M Z)`) preserves exact event probabilities
without bias for every event `s : Finset (Fin n)` and every `0 < Z ≤ M`. -/
theorem chance_mod_cutoff {n : Nat} (g : Nat → Option Nat) (M Z : Nat)
    (hpos : 0 < Z) (hZM : Z ≤ M) (s : Finset (Fin n)) :
    chance (fun x => g (x % Z)) (cutoff M Z) s = chance g Z s := by
  unfold chance
  have hqpos : (0 : ℝ) < (M / Z : Nat) := by
    exact_mod_cast Nat.div_pos hZM hpos
  have hcut : (cutoff M Z : ℝ) = ((M / Z : Nat) : ℝ) * (Z : ℝ) := by
    unfold cutoff
    push_cast
    rfl
  have hnum : (∑ i ∈ s, (occurrences (fun x => g (x % Z)) (cutoff M Z) i.val : ℝ)) =
      ((M / Z : Nat) : ℝ) * (∑ i ∈ s, (occurrences g Z i.val : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [occurrences_mod_cutoff g M Z i.val hpos, Nat.cast_mul]
  rw [hnum, hcut]
  exact mul_div_mul_left _ _ hqpos.ne'

/-! ### Unsigned 32-Bit Prefix Scans & Mass / Height Overflow Bounds -/

def add32 (x y : Nat) : Nat := (x + y) % 2 ^ 32

theorem scan32 (xs : List Nat) :
    xs.foldr add32 0 = xs.sum % 2 ^ 32 := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldr_cons, List.sum_cons, ih, add32, Nat.add_mod_mod]

theorem prefix32 (xs : List Nat) (i : Nat) (h : xs.sum < 2 ^ 32) :
    (xs.take i).foldr add32 0 = pref xs i := by
  have a := List.take_append_drop i xs
  have b := congrArg List.sum a
  rw [List.sum_append] at b
  rw [scan32, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- Total quantized mass bound: any list of binary32 unit values summing to at most
`3_000_000_000 * 2^118` (approx. `1.397` total mass) yields quantized sum `Z ≤ 3_000_000_000 < 2^32`. -/
theorem mass_bound_3e9 (us : List Nat)
    (hnorm : us.sum ≤ 3000000000 * 2 ^ 118) :
    (us.map units).sum ≤ 3000000000 ∧ (us.map units).sum < 2 ^ 32 := by
  have hmul : (us.map units).sum * 2 ^ 118 ≤ us.sum := by
    clear hnorm
    induction us with
    | nil => simp
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      have h1 : units u * 2 ^ 118 ≤ u := by
        unfold units
        exact le_trans (Nat.mul_le_mul_right (2 ^ 118) (Nat.min_le_left _ _))
          (Nat.div_mul_le_self u (2 ^ 118))
      exact Nat.add_le_add h1 ih
  have hle : (us.map units).sum ≤ 3000000000 :=
    Nat.le_of_mul_le_mul_right (le_trans hmul hnorm) (Nat.two_pow_pos 118)
  exact ⟨hle, by omega⟩

theorem products (x y : Nat) (hx : x ≤ 3000000000) (hy : y ≤ 3000000000) :
    x * y ≤ 9000000000000000000 :=
  Nat.mul_le_mul hx hy

theorem height_range (p q : Int) (hp : 0 ≤ p ∧ p ≤ 9000000000000000000)
    (hq : 0 ≤ q ∧ q ≤ 9000000000000000000) :
    -(2 ^ 63) ≤ p - q ∧ p - q < 2 ^ 63 := by omega

theorem slot_geometry (g j : Nat) (hg : g < 2048) (hj : j < 128) :
    (g + j * 2048 < 163840 ↔ j < 80) ∧ g + j * 2048 < 262144 := by omega

/-! ### PRNG Stream Separation & Speculative Commit Length -/

theorem seq_separate (i j : Nat) : 3 * i ≠ 3 * j + 2 := by omega

theorem draft_key (seed : Nat) (_h : seed < 2 ^ 64) :
    (seed + 1000000007) % (2 ^ 64) ≠ seed := by omega

theorem draft_positions (p q s t : Nat) (hp : p < 10000019) (hq : q < 10000019) :
    p + (s + 1) * 10000019 = q + (t + 1) * 10000019 ↔ p = q ∧ s = t := by omega

theorem outside_domain_collision :
    (10000019 : Nat) + (0 + 1) * 10000019 = 0 + (1 + 1) * 10000019 := by decide

def acceptedRun : List Bool → Nat
  | true :: rest => 1 + acceptedRun rest
  | _ => 0

theorem committed (xs : List Bool) :
    1 ≤ acceptedRun (xs ++ [false]) + 1 ∧
    acceptedRun (xs ++ [false]) + 1 ≤ xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b
    · simp [acceptedRun]
    · simp [acceptedRun]; omega

#print axioms clip_invariant
#print axioms crossing
#print axioms filter_intersection
#print axioms cutoff_eq_sub_mod
#print axioms residue
#print axioms occurrences_mod_cutoff
#print axioms chance_mod_cutoff
#print axioms prefix32
#print axioms mass_bound_3e9
#print axioms products
#print axioms height_range
#print axioms slot_geometry
#print axioms draft_positions
#print axioms committed
end Sampling.IntegerBounds
end
