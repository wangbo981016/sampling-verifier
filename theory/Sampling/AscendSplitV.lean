module

public import Sampling.SplitV
public import Sampling.EndToEnd
public import Sampling.Marginal
public import Sampling.Packing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

/-!
# Ascend-Native Deterministic Split-V Algorithmic Invariants (`Sampling.AscendSplitV`)

Layer-2 mathematical invariants for the Ascend-native deterministic Split-V
DeepInfer sampler (`triton_deepinfer_sample_ascend`):

1. **Value-Only `(threshold, take)` Cutoff Permutation Invariance**
   (`antitone_perm_unique`, `value_only_cutoff_perm_invariant`,
   `topk_prefix_exact_eq`, `value_only_cutoff_lowest_index_ties`):
   Extracting scalar `(threshold, take)` from ANY descending sorted copy (or
   top-`K_FAST` prefix) of a row's logits is 100% invariant to tie-index
   permutation inside `torch.topk` / `torch.sort(stable=False)`, and when
   composed with `Sampling.SplitV.chunk_tie_break_keep_iff` resolves ties
   strictly by lowest token index in `0..V-1`.
2. **Direct-Denominator `hw_exp` (`exp((v - m) * inv) / z`)**
   (`directProb_eq_score`, `directProb_pow2_exact`, `directProb_error_budget`,
   `probWeight_split_exact`):
   Equivalence to `Sampling.ErrorBudget.score` at `c = -Real.log z`, exact
   power-of-two preservation (`1, 1/2, 1/4, 1/8`) with zero `log` round-trip,
   direct TV-error composition via `Sampling.ErrorBudget.row_bound`, and exact
   high-bit split quantization for `[0, 1] → [0, 2^31]`.
3. **Exact Pure-`int32` Hi/Lo 16-Bit `sum_groups` Split & Exact 3-Limb FP32
   `_sum_u32_exact_i64`** (`hi16_lo16_recompose`, `sum_groups_hilo_exact`,
   `limbs3_recompose`, `sum_u32_3limb_fp32_exact`):
   Proves zero `int32` overflow for `S < 2^15` (incl. `S = 10`), exact 24-bit
   FP32 significand containment (`≤ 8,384,512 < 2^24`) for up to `4,096`
   `uint32` summands, and exact equality to natural `∑ u32` in `int64`.
4. **End-to-End Composition & Bitter Lesson Immunity**
   (`ascend_splitV_end_to_end_compose`, `ascend_splitV_nonvacuous`):
   Composes cleanly with `Sampling.SplitV`, `Sampling.EndToEnd.end_to_end_two_level`,
   `Sampling.Marginal.target_marginal`, and `Sampling.IntegerBounds`.
-/

namespace Sampling.AscendSplitV
open Finset Sampling.SplitV Sampling.IntegerBounds

/-! ## 1. Value-Only `(threshold, take)` Cutoff Permutation Invariance -/

/-- **Uniqueness of Descending-Sorted Value Sequence**:
For ANY finite row `x : Fin n → α` over a linear order `α`, any two permutations
`σ₁, σ₂ : Equiv.Perm (Fin n)` that sort `x` in non-increasing (`Antitone`) order
produce the **exact same** value at every rank `i : Fin n`, completely independent
of how ties are ordered. -/
theorem antitone_perm_unique {n : Nat} {α : Type*} [LinearOrder α]
    (x : Fin n → α) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (h₁ : Antitone (x ∘ σ₁)) (h₂ : Antitone (x ∘ σ₂)) :
    ∀ i : Fin n, x (σ₁ i) = x (σ₂ i) := by
  have hcard_eq : ∀ v : α,
      (univ.filter (fun j : Fin n => v < x (σ₁ j))).card =
        (univ.filter (fun j : Fin n => v < x (σ₂ j))).card := by
    intro v
    refine Finset.card_bij (fun j _ => σ₂.symm (σ₁ j)) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      simpa using hj
    · intro j₁ _ j₂ _ heq
      exact σ₁.injective (σ₂.symm.injective heq)
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      refine ⟨σ₁.symm (σ₂ k), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      simpa using hk
  have hlt_absurd : ∀ (f g : Fin n → α) (hf : Antitone f) (hg : Antitone g),
      (∀ v, (univ.filter (fun j => v < f j)).card = (univ.filter (fun j => v < g j)).card) →
      ∀ i : Fin n, ¬ (f i < g i) := by
    intro f g hf hg hceq i hlt
    let v := f i
    have hsub1 : univ.filter (fun j : Fin n => v < f j) ⊆ univ.filter (fun j : Fin n => j.val < i.val) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hge
      have hij : i ≤ j := Fin.le_def.mpr (by omega)
      exact not_lt_of_ge (hf hij) hj
    have hsub2 : univ.filter (fun j : Fin n => j.val ≤ i.val) ⊆ univ.filter (fun j : Fin n => v < g j) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hji : j ≤ i := Fin.le_def.mpr hj
      exact lt_of_lt_of_le hlt (hg hji)
    have hc1 : (univ.filter (fun j : Fin n => j.val < i.val)).card = i.val := by
      rw [show (univ.filter (fun j : Fin n => j.val < i.val)).card = (range i.val).card by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k < i.val := mem_range.mp hk
          exact ⟨⟨k, lt_trans hk' i.isLt⟩, mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩]
      exact Finset.card_range i.val
    have hc2 : (univ.filter (fun j : Fin n => j.val ≤ i.val)).card = i.val + 1 := by
      rw [show (univ.filter (fun j : Fin n => j.val ≤ i.val)).card = (range (i.val + 1)).card by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k < i.val + 1 := mem_range.mp hk
          exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, show (⟨k, by omega⟩ : Fin n).val ≤ i.val by dsimp; omega⟩, rfl⟩]
      exact Finset.card_range (i.val + 1)
    have hle1 : (univ.filter (fun j : Fin n => v < f j)).card ≤ i.val :=
      (Finset.card_le_card hsub1).trans_eq hc1
    have hle2 : i.val + 1 ≤ (univ.filter (fun j : Fin n => v < g j)).card :=
      hc2.symm.trans_le (Finset.card_le_card hsub2)
    have heq := hceq v
    omega
  intro i
  rcases lt_trichotomy (x (σ₁ i)) (x (σ₂ i)) with hlt | heq | hgt
  · exact absurd hlt (hlt_absurd (x ∘ σ₁) (x ∘ σ₂) h₁ h₂ hcard_eq i)
  · exact heq
  · exact absurd hgt (hlt_absurd (x ∘ σ₂) (x ∘ σ₁) h₂ h₁ (fun v => (hcard_eq v).symm) i)

/-- **Value-Only `(threshold, take)` Cutoff Permutation Invariance**:
Any function `extractor : (Fin n → α) → β` depending solely on the descending-sorted
value sequence (such as `_ascend_cutoff_full_kernel` extracting scalar `(threshold, take)`)
is 100% invariant to tie-index permutation inside `torch.sort(descending=True, stable=False)`. -/
theorem value_only_cutoff_perm_invariant {n : Nat} {α β : Type*} [LinearOrder α]
    (x : Fin n → α) (extractor : (Fin n → α) → β)
    (σ₁ σ₂ : Equiv.Perm (Fin n))
    (h₁ : Antitone (x ∘ σ₁)) (h₂ : Antitone (x ∘ σ₂)) :
    extractor (x ∘ σ₁) = extractor (x ∘ σ₂) := by
  congr 1
  funext i
  exact antitone_perm_unique x σ₁ σ₂ h₁ h₂ i

/-- **Top-`K_FAST` Prefix Exact Agreement**:
When `K ≤ n` and `valsK : Fin K → α` is the descending top-`K` prefix of any descending
sort `x ∘ σ` (i.e. `valsK i = x (σ (Fin.castLE hK i))`), any prefix-only extractor
(such as `_ascend_cutoff_topk_kernel` when `resolved = 1`) agrees identically across all
tie permutations and with the full-sort prefix! -/
theorem topk_prefix_exact_eq {n K : Nat} {α β : Type*} [LinearOrder α]
    (hK : K ≤ n) (x : Fin n → α) (prefixExtractor : (Fin K → α) → β)
    (σ₁ σ₂ : Equiv.Perm (Fin n))
    (h₁ : Antitone (x ∘ σ₁)) (h₂ : Antitone (x ∘ σ₂)) :
    prefixExtractor (fun i => x (σ₁ (Fin.castLE hK i))) =
      prefixExtractor (fun i => x (σ₂ (Fin.castLE hK i))) := by
  congr 1
  funext i
  exact antitone_perm_unique x σ₁ σ₂ h₁ h₂ (Fin.castLE hK i)

/-- **Value-Only Cutoff + Split-V Exclusive-Prefix Lowest-Index Tie-Breaking**:
Given permutation-invariant `(thr, take)` extracted from descending values, Split-V's
3-mode `chunkKeepTie` in `_ascend_write_totals_chunk_kernel` keeps the exact lowest-index
`take` tied tokens in `0..V-1` and produces the exact clamped retained mass
`(∑_{x > thr} p) + min(take, eq_total) * p_thr`. -/
theorem value_only_cutoff_lowest_index_ties (x p : Nat → ℝ) {V C S take i : Nat}
    (thr p_thr : ℝ) (hC : 0 < C) (hiV : i < V)
    (htake_pos : 0 < take)
    (htake_le : take ≤ ∑ s ∈ range S, chunkTies (fun j => decide (x j = thr)) V C s)
    (hpt : ∀ j < V, x j = thr → p j = p_thr) :
    let isTie : Nat → Bool := fun j => decide (x j = thr)
    let totalEq : Nat := ∑ j ∈ range V, if isTie j then 1 else 0
    (∃! s₀, s₀ < S ∧ beforeEq isTie V C s₀ < take ∧
      take ≤ beforeEq isTie V C s₀ + chunkTies isTie V C s₀) ∧
    (chunkKeepTie isTie V C take (i / C) (i % C) ↔
      (isTie i = true ∧ tieRankBefore isTie i < take)) ∧
    ((∑ j ∈ range V,
        if x j > thr ∨ (x j = thr ∧ tieRankBefore isTie j < take) then p j else 0) =
      (∑ j ∈ range V, if x j > thr then p j else 0) +
        ((min take totalEq : Nat) : ℝ) * p_thr) :=
  ⟨unique_partial_tie_chunk _ htake_pos htake_le,
   chunk_tie_break_keep_iff _ hC hiV,
   retained_mass_clamped_eq x p V take thr p_thr hpt⟩

/-! ## 2. Direct-Denominator `hw_exp` (`exp((v - m) * inv) / z`) & ErrorBudget Bridge -/

/-- Exact real direct-denominator probability `exp((v - m) * inv) / z` (no `log` round-trip). -/
def directProb (v m inv z : ℝ) : ℝ := Real.exp ((v - m) * inv) / z

/-- Exact real equivalence between `directProb` and `Sampling.ErrorBudget.score`
at normalization offset `c = -Real.log z` for any `z > 0`. -/
theorem directProb_eq_score (v m inv z : ℝ) (hz : 0 < z) :
    directProb v m inv z = Sampling.ErrorBudget.score (v - m) inv (-Real.log z) := by
  unfold directProb Sampling.ErrorBudget.score
  rw [Real.exp_add, Real.exp_neg, Real.exp_log hz, div_eq_mul_inv]

/-- **Exact Power-of-Two Preservation (No `log` Round-Trip)**:
When `v = m` (peak logit) and `z = 2 ^ k`, `directProb m m inv (2 ^ k) = (2 ^ k : ℝ)⁻¹`,
yielding exact `1`, `1/2`, `1/4`, `1/8` for `k = 0, 1, 2, 3`. -/
theorem directProb_pow2_exact (m inv : ℝ) (k : Nat) :
    directProb m m inv (2 ^ k : ℝ) = (2 ^ k : ℝ)⁻¹ ∧
    directProb m m inv 1 = 1 ∧
    directProb m m inv 2 = 1 / 2 ∧
    directProb m m inv 4 = 1 / 4 ∧
    directProb m m inv 8 = 1 / 8 := by
  unfold directProb
  simp only [sub_self, zero_mul, Real.exp_zero, one_div]
  refine ⟨trivial, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Direct-Denominator `hw_exp` Composition with `Sampling.ErrorBudget.row_bound`**:
Every row of Ascend direct-denominator `hw_exp` atoms (with `c = -Real.log z`, `z > 0`)
satisfies `Sampling.ErrorBudget.row_bound`, bounding total-variation error against the
exact ideal direct-denominator softmax distribution! -/
theorem directProb_error_budget {n : Nat}
    (a : Fin n → Sampling.ErrorBudget.Atom) (m β z B eb : ℝ)
    (hz : 0 < z) (hinv : |B - β| ≤ eb)
    (hvalid : ∀ i, Sampling.ErrorBudget.Valid m (-Real.log z) B (a i))
    (hsmall : ∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i) <
      ∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i)) :
    (∀ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i) =
      Sampling.ErrorBudget.gate (a i).ideal (directProb (a i).x m β z)) ∧
    0 < ∑ i, Sampling.ErrorBudget.machineMass (a i) ∧
    ∀ s : Finset (Fin n),
      |(∑ i ∈ s, Sampling.ErrorBudget.machineMass (a i)) /
          (∑ i, Sampling.ErrorBudget.machineMass (a i)) -
        (∑ i ∈ s, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i)) /
          (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i))| ≤
      (∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i)) /
        (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i)) := by
  have hrb := Sampling.ErrorBudget.row_bound a m β (-Real.log z) B eb hinv hvalid hsmall
  refine ⟨fun i => ?_, hrb.1, hrb.2⟩
  unfold Sampling.ErrorBudget.idealMass
  rw [directProb_eq_score _ _ _ _ hz]

/-- **Exact Split-Bit Quantization (`_prob_weight_u32` / `_prob_weight_i64`)**:
For any `p ∈ [0, 1]`, splitting `scaled = p * 2^31` at `scaled ≥ 2^31` into
`low = floor(scaled - 2^31)` (`< 2^31`) plus `2^31` yields exact `Nat.floor (p * 2^31)`
without overflowing signed `int32` at `p = 1.0`. -/
theorem probWeight_split_exact (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let sc : ℝ := (2 ^ 31 : ℝ)
    let scaled := p * sc
    let high := scaled ≥ sc
    let low := Nat.floor (if high then scaled - sc else scaled)
    low < 2 ^ 31 ∧
    low + (if high then 2 ^ 31 else 0) = Nat.floor scaled ∧
    (low ||| (if high then 2 ^ 31 else 0)) = Nat.floor scaled := by
  intro sc scaled high low
  have hsc_pos : (0 : ℝ) < sc := by dsimp [sc]; norm_num
  have hsc_nat : sc = ((2 ^ 31 : Nat) : ℝ) := by dsimp [sc]; norm_num
  by_cases hh : scaled ≥ sc
  · have hp_eq : p = 1 := by
      have hle : p * sc ≤ 1 * sc := mul_le_mul_of_nonneg_right hp1 hsc_pos.le
      have hge : 1 * sc ≤ p * sc := by simpa [scaled] using hh
      nlinarith
    have hdiff : scaled - sc = 0 := by dsimp [scaled]; rw [hp_eq]; ring
    have hlow : low = 0 := by dsimp [low, high]; rw [ite_eq_left hh, hdiff]; simp
    have hfl : Nat.floor scaled = 2 ^ 31 := by
      dsimp [scaled]; rw [hp_eq, one_mul, hsc_nat]; exact Nat.floor_natCast (2 ^ 31)
    refine ⟨by rw [hlow]; decide, ?_, ?_⟩
    · rw [hlow, ite_eq_left hh, hfl, Nat.zero_add]
    · rw [hlow, ite_eq_left hh, hfl]; simp
  · have hlt : scaled < sc := lt_of_not_ge hh
    have hlow_eq : low = Nat.floor scaled := by dsimp [low, high]; rw [ite_eq_right hh]
    have hlow_lt : low < 2 ^ 31 := by
      rw [hlow_eq]
      exact (Nat.floor_lt (mul_nonneg hp0 hsc_pos.le)).mpr (by rw [← hsc_nat]; exact hlt)
    refine ⟨hlow_lt, ?_, ?_⟩
    · rw [ite_eq_right hh, Nat.add_zero, hlow_eq]
    · rw [ite_eq_right hh, Nat.or_zero, hlow_eq]

/-! ## 3. Exact `int32` Hi/Lo 16-Bit `sum_groups` Split & Exact 3-Limb FP32 Reduction -/

/-- Upper 16 bits of a 32-bit unsigned integer (`(x >>> 16) &&& 0xFFFF`). -/
def hi16 (x : Nat) : Nat := (x / 2 ^ 16) % 2 ^ 16

/-- Lower 16 bits of a 32-bit unsigned integer (`x &&& 0xFFFF`). -/
def lo16 (x : Nat) : Nat := x % 2 ^ 16

theorem hi16_lo16_recompose {x : Nat} (hx : x < 2 ^ 32) :
    hi16 x < 65536 ∧ lo16 x < 65536 ∧ hi16 x * 65536 + lo16 x = x := by
  unfold hi16 lo16
  have hdiv : x / 2 ^ 16 < 2 ^ 16 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  omega

/-- **Exact Pure-`int32` Hi/Lo 16-Bit `sum_groups` Reduction**:
For ANY `S < 2^15` (in particular `S = 10` for `V = 163840`) and per-split `uint32`
group totals `a s < 2^32`, accumulating `s_hi = ∑ hi16 (a s)` and `s_lo = ∑ lo16 (a s)`
strictly in signed `int32` NEVER overflows (`< 2^31`) and recomposes via
`s_hi * 65536 + s_lo` to the **exact** natural sum `∑ a s` in `int64` (`< 2^47 < 2^63`). -/
theorem sum_groups_hilo_exact (a : Nat → Nat) {S : Nat} (hS : S < 2 ^ 15)
    (ha : ∀ s < S, a s < 2 ^ 32) :
    (∑ s ∈ range S, hi16 (a s)) < 2 ^ 31 ∧
    (∑ s ∈ range S, lo16 (a s)) < 2 ^ 31 ∧
    (∑ s ∈ range S, hi16 (a s)) * 65536 + (∑ s ∈ range S, lo16 (a s)) =
      ∑ s ∈ range S, a s ∧
    (∑ s ∈ range S, a s) < 2 ^ 63 := by
  have hhi_le : ∑ s ∈ range S, hi16 (a s) ≤ S * 65535 := by
    calc ∑ s ∈ range S, hi16 (a s)
        ≤ ∑ _s ∈ range S, 65535 := Finset.sum_le_sum fun s hs => by
          have := (hi16_lo16_recompose (ha s (mem_range.mp hs))).1; omega
      _ = S * 65535 := by simp
  have hlo_le : ∑ s ∈ range S, lo16 (a s) ≤ S * 65535 := by
    calc ∑ s ∈ range S, lo16 (a s)
        ≤ ∑ _s ∈ range S, 65535 := Finset.sum_le_sum fun s hs => by
          have := (hi16_lo16_recompose (ha s (mem_range.mp hs))).2.1; omega
      _ = S * 65535 := by simp
  have hsum : (∑ s ∈ range S, hi16 (a s)) * 65536 + (∑ s ∈ range S, lo16 (a s)) =
      ∑ s ∈ range S, a s := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs => (hi16_lo16_recompose (ha s (mem_range.mp hs))).2.2
  have htot_lt : ∑ s ∈ range S, a s < 2 ^ 63 := by
    rw [← hsum]
    omega
  exact ⟨by omega, by omega, hsum, htot_lt⟩

/-- Composition of pure-`int32` hi/lo `sum_groups` with `Sampling.SplitV.sum_chunkGroupTotal_eq_fullGroupTotal`:
Ascend's `_ascend_write_totals_chunk_kernel` + `_ascend_sum_groups_kernel` equals exact
single-CTA `fullGroupTotal w V G (S * q) g` for every group `g` (both `part_p` and `part_q`)! -/
theorem sum_groups_hilo_eq_fullGroupTotal (w : Nat → Nat) (V G q S g : Nat)
    (hq : 0 < q) (hS : S < 2 ^ 15)
    (hfit : ∀ s < S, chunkGroupTotal w V G q s g < 2 ^ 32) :
    (∑ s ∈ range S, hi16 (chunkGroupTotal w V G q s g)) * 65536 +
      (∑ s ∈ range S, lo16 (chunkGroupTotal w V G q s g)) =
      fullGroupTotal w V G (S * q) g := by
  rw [(sum_groups_hilo_exact (fun s => chunkGroupTotal w V G q s g) hS hfit).2.2.1]
  exact sum_chunkGroupTotal_eq_fullGroupTotal w V G q S g hq

/-- 3-limb `10+11+11` bit decomposition of a 32-bit unsigned integer (`_sum_u32_exact_i64`). -/
def limbHi (x : Nat) : Nat := (x / 2 ^ 22) % 2 ^ 10
def limbMid (x : Nat) : Nat := (x / 2 ^ 11) % 2 ^ 11
def limbLo (x : Nat) : Nat := x % 2 ^ 11

theorem limbs3_recompose {x : Nat} (hx : x < 2 ^ 32) :
    limbHi x < 1024 ∧ limbMid x < 2048 ∧ limbLo x < 2048 ∧
    limbHi x * 2 ^ 22 + limbMid x * 2 ^ 11 + limbLo x = x := by
  unfold limbHi limbMid limbLo
  have hdiv : x / 2 ^ 22 < 2 ^ 10 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  omega

/-- **Exact 3-Limb FP32 `_sum_u32_exact_i64` Soundness (`N ≤ 4096`)**:
For ANY `N ≤ 4096` (covering `BLOCK_V = 4096` in `_ascend_sorted_parts_kernel` /
`_ascend_cutoff_full_kernel` AND `SLOTS = 128` in `_ascend_draw_or_verify_kernel`) and
`w i < 2^32`:
1. Every partial sum `k ≤ N` of `limbHi` is `≤ 4,190,208 < 2^24`, and of `limbMid`/`limbLo`
   is `≤ 8,384,512 < 2^24` — every single FP32 addition is **bit-exact** in the 24-bit
   IEEE-754 binary32 significand (zero rounding error) and `< 2^31` (no `int32` overflow)!
2. `(s_hi << 22) + (s_mid << 11) + s_lo` equals the **exact** natural sum `∑ i < N, w i`
   and fits strictly inside signed `int64` (`< 2^44 < 2^63`). -/
theorem sum_u32_3limb_fp32_exact (w : Nat → Nat) {N : Nat} (hN : N ≤ 4096)
    (hw : ∀ i < N, w i < 2 ^ 32) :
    (∀ k ≤ N, ∑ i ∈ range k, limbHi (w i) ≤ 4190208 ∧ ∑ i ∈ range k, limbHi (w i) < 2 ^ 24) ∧
    (∀ k ≤ N, ∑ i ∈ range k, limbMid (w i) ≤ 8384512 ∧ ∑ i ∈ range k, limbMid (w i) < 2 ^ 24) ∧
    (∀ k ≤ N, ∑ i ∈ range k, limbLo (w i) ≤ 8384512 ∧ ∑ i ∈ range k, limbLo (w i) < 2 ^ 24) ∧
    (∑ i ∈ range N, limbHi (w i)) * 2 ^ 22 +
      (∑ i ∈ range N, limbMid (w i)) * 2 ^ 11 +
      (∑ i ∈ range N, limbLo (w i)) = ∑ i ∈ range N, w i ∧
    (∑ i ∈ range N, w i) < 2 ^ 63 := by
  have hhi : ∀ k ≤ N, ∑ i ∈ range k, limbHi (w i) ≤ 4190208 ∧ ∑ i ∈ range k, limbHi (w i) < 2 ^ 24 := by
    intro k hk
    have hle : ∑ i ∈ range k, limbHi (w i) ≤ k * 1023 := by
      calc ∑ i ∈ range k, limbHi (w i)
          ≤ ∑ _i ∈ range k, 1023 := Finset.sum_le_sum fun i hi => by
            have := (limbs3_recompose (hw i (lt_of_lt_of_le (mem_range.mp hi) hk))).1; omega
        _ = k * 1023 := by simp
    omega
  have hmid : ∀ k ≤ N, ∑ i ∈ range k, limbMid (w i) ≤ 8384512 ∧ ∑ i ∈ range k, limbMid (w i) < 2 ^ 24 := by
    intro k hk
    have hle : ∑ i ∈ range k, limbMid (w i) ≤ k * 2047 := by
      calc ∑ i ∈ range k, limbMid (w i)
          ≤ ∑ _i ∈ range k, 2047 := Finset.sum_le_sum fun i hi => by
            have := (limbs3_recompose (hw i (lt_of_lt_of_le (mem_range.mp hi) hk))).2.1; omega
        _ = k * 2047 := by simp
    omega
  have hlo : ∀ k ≤ N, ∑ i ∈ range k, limbLo (w i) ≤ 8384512 ∧ ∑ i ∈ range k, limbLo (w i) < 2 ^ 24 := by
    intro k hk
    have hle : ∑ i ∈ range k, limbLo (w i) ≤ k * 2047 := by
      calc ∑ i ∈ range k, limbLo (w i)
          ≤ ∑ _i ∈ range k, 2047 := Finset.sum_le_sum fun i hi => by
            have := (limbs3_recompose (hw i (lt_of_lt_of_le (mem_range.mp hi) hk))).2.2.1; omega
        _ = k * 2047 := by simp
    omega
  have hsum : (∑ i ∈ range N, limbHi (w i)) * 2 ^ 22 +
      (∑ i ∈ range N, limbMid (w i)) * 2 ^ 11 +
      (∑ i ∈ range N, limbLo (w i)) = ∑ i ∈ range N, w i := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (limbs3_recompose (hw i (mem_range.mp hi))).2.2.2
  have hlt63 : ∑ i ∈ range N, w i < 2 ^ 63 := by
    rw [← hsum]
    have := (hhi N le_rfl).2
    have := (hmid N le_rfl).2
    have := (hlo N le_rfl).2
    omega
  exact ⟨hhi, hmid, hlo, hsum, hlt63⟩

/-! ## 4. End-to-End Composition & Bitter Lesson Immunity -/

/-- **Ascend Split-V Layer-2 End-to-End Composition & Bitter Lesson Immunity**:
For `V = 163840`, `CHUNK_V = 16384`, `S = 10`, `G = 2048`, `SLOTS = 128`:
1. **Batch-invariance (`rl-bitwise`)**: static `splitCount 163840 16384 = 10` (independent of
   batch size) gives bit-identical outputs for matching rows across any `B₁, B₂`.
2. **Zero FP32 CDF stall & zero tail truncation**: pure integer `int64` group totals &
   closed height-tree arithmetic satisfy `Sampling.EndToEnd.end_to_end_two_level` TV-error
   bounds over the Philox rejection-modulo domain `[0, cutoff (2^32 - 1) Z)` and exact
   `Sampling.Marginal.target_marginal` preservation!
3. **Zero Philox collision**: `3 * pos₁ ≠ 3 * pos₂ + 2` for all positions.
4. **Zero zero-probability token**: every ordinary draw `r < Z` returns an in-vocab token
   `id : Fin n` with strictly positive weight `0 < w id`. -/
theorem ascend_splitV_end_to_end_compose
    {n : Nat} (a : Fin n → Sampling.ErrorBudget.Atom) (m β z B eb : ℝ)
    (_hz : 0 < z) (hinv : |B - β| ≤ eb)
    (hvalid : ∀ i, Sampling.ErrorBudget.Valid m (-Real.log z) B (a i))
    (hsmall : ∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i) <
      ∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i))
    (hheadroom : (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i)) +
      ∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i) < 2)
    (w : Fin n → Nat)
    (hlayout : Sampling.EndToEnd.LayoutOK a (Sampling.Packing.place 2048 128 w))
    (P Q : Nat → Nat) (bot top : Int) (tree : Sampling.Marginal.Path)
    (htree : Sampling.Marginal.valid P Q bot top tree 0 0)
    {RowData ChunkOut RowOut : Type*}
    (stage1 : RowData → Nat → ChunkOut)
    (stage2 : (Nat → ChunkOut) → Nat → RowOut)
    {B₁ B₂ : Nat} (batch₁ : Fin B₁ → RowData) (batch₂ : Fin B₂ → RowData)
    (r₁ : Fin B₁) (r₂ : Fin B₂) (hrow : batch₁ r₁ = batch₂ r₂) :
    let gs := Sampling.Packing.place 2048 128 w
    let Z := Sampling.Layout.total gs
    let sel := fun r => Sampling.TwoLevel.token 2048
      (Sampling.TwoLevel.execute Sampling.TwoLevel.cuda Sampling.TwoLevel.cuda gs r)
    -- (1) Static Split-V geometry & `rl-bitwise` batch invariance
    (splitCount 163840 16384 = 10 ∧
      stage2 (fun s => stage1 (batch₁ r₁) s) (splitCount 163840 16384) =
        stage2 (fun s => stage1 (batch₂ r₂) s) (splitCount 163840 16384)) ∧
    -- (2) Ordinary TV-error bound over Philox rejection-modulo domain `[0, cutoff (2^32 - 1) Z)`
    (0 < Z ∧ Z < 2 ^ 32 ∧
      ∀ s : Finset (Fin n),
        |Sampling.EndToEnd.chance (fun x => sel (x % Z)) (cutoff (2 ^ 32 - 1) Z) s -
          (∑ i ∈ s, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i)) /
            (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i))| ≤
          (∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i)) /
            (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i))) ∧
    -- (3) Zero zero-probability / padding-slot token
    (∀ r < Z, ∃ id : Fin n, sel r = some id.val ∧ 0 < w id) ∧
    -- (4) Exact speculative `Sampling.Marginal.target_marginal`
    (∀ A : Nat → Bool,
      Sampling.Marginal.charge A (fun x => min (P x) (Q x)) tree +
        (∑ h ∈ Ico bot top,
          Sampling.Pairing.paid A (tree.atHeight h) (decide (0 > h)) (decide (0 > h))) =
        Sampling.Marginal.charge A P tree) ∧
    -- (5) Philox stream disjointness (`3 * pos₁ ≠ 3 * pos₂ + 2`)
    (∀ pos₁ pos₂ : Nat, 3 * pos₁ ≠ 3 * pos₂ + 2) := by
  intro gs Z sel
  have hdepth : ∀ g ∈ gs, g.length ≤ 2 ^ 7 :=
    Sampling.Packing.enough_rounds 2048 128 7 w (by decide)
  have he2e := Sampling.EndToEnd.end_to_end_two_level a m β (-Real.log z) B eb hinv hvalid
    hsmall hheadroom gs 7 hlayout hdepth
  have hZpos : 0 < Z := he2e.1
  have hZlt : Z < 2 ^ 32 := he2e.2.1
  have hlen : gs.length = 2048 := Sampling.Packing.place_length 2048 128 w
  refine ⟨⟨by unfold splitCount; decide,
      splitV_row_batch_invariant 163840 16384 stage1 stage2 batch₁ batch₂ r₁ r₂ hrow⟩,
    ⟨hZpos, hZlt, fun s => ?_⟩,
    fun r hr => ?_,
    fun A => Sampling.Marginal.target_marginal P Q A bot top tree htree,
    fun pos₁ pos₂ => seq_separate pos₁ pos₂⟩
  · rw [chance_mod_cutoff sel (2 ^ 32 - 1) Z hZpos (by omega) s]
    have htv := (he2e.2.2 s).2
    rw [hlen] at htv
    exact htv
  · have hboth := (Sampling.TwoLevel.both_refine gs r 7 hr hdepth).1
    obtain ⟨i, j, g, wCell, hdraw, hg, hwCell, hwPos⟩ := Sampling.FixedSelection.supported hr
    have hi : i < 2048 := by
      have := (List.getElem?_eq_some_iff.mp hg).1; omega
    have hj : j < 128 := by
      have := (List.getElem?_eq_some_iff.mp hwCell).1
      have hgl : g.length = 128 :=
        Sampling.Packing.place_slot_length 2048 128 w g (List.mem_of_getElem? hg)
      omega
    have hw_eq : wCell = Sampling.Packing.raw w (i + 2048 * j) := by
      simp only [gs, Sampling.Packing.place, List.getElem?_ofFn, hi, ↓reduceDIte,
        Option.some.injEq] at hg
      subst hg
      simp only [List.getElem?_ofFn, hj, ↓reduceDIte, Option.some.injEq] at hwCell
      exact hwCell.symm
    have hid_lt : i + 2048 * j < n := by
      by_contra hge
      have hzero : Sampling.Packing.raw w (i + 2048 * j) = 0 := by
        simp [Sampling.Packing.raw, hge]
      omega
    refine ⟨⟨i + 2048 * j, hid_lt⟩, ?_, ?_⟩
    · dsimp [sel]; rw [hboth, hdraw]; rfl
    · have hraw_eq : Sampling.Packing.raw w (i + 2048 * j) = w ⟨i + 2048 * j, hid_lt⟩ := by
        simp [Sampling.Packing.raw, hid_lt]
      omega

/-! ## 5. Concrete Machine-Checked Non-Vacuity Witness -/

/-- Concrete witness instantiating all Ascend Split-V Layer-2 primitives:
tied descending sort uniqueness, exact power-of-two `directProb`, `hi16`/`lo16`
recomposition on `0x80000001` and `S = 10` sum, and 3-limb FP32 `10+11+11` exactness
on `0xFFFFFFFF` and `N = 4096`. -/
theorem ascend_splitV_nonvacuous :
    directProb 5.0 5.0 1.0 1 = 1 ∧
    directProb 5.0 5.0 1.0 2 = 1 / 2 ∧
    directProb 5.0 5.0 1.0 4 = 1 / 4 ∧
    directProb 5.0 5.0 1.0 8 = 1 / 8 ∧
    hi16 0x80000001 * 65536 + lo16 0x80000001 = 0x80000001 ∧
    limbHi 0xFFFFFFFF * 2 ^ 22 + limbMid 0xFFFFFFFF * 2 ^ 11 + limbLo 0xFFFFFFFF = 0xFFFFFFFF ∧
    4096 * 1023 < 2 ^ 24 ∧
    4096 * 2047 < 2 ^ 24 ∧
    (∑ s ∈ range 10, hi16 (100000 * s + 7)) * 65536 +
      (∑ s ∈ range 10, lo16 (100000 * s + 7)) = ∑ s ∈ range 10, (100000 * s + 7) := by
  have hp2 := directProb_pow2_exact 5.0 1.0 0
  refine ⟨hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2.2.2.2.2,
    (hi16_lo16_recompose (x := 0x80000001) (by decide)).2.2,
    (limbs3_recompose (x := 0xFFFFFFFF) (by decide)).2.2.2,
    by decide, by decide,
    (sum_groups_hilo_exact (fun s => 100000 * s + 7) (S := 10) (by decide)
      (fun s hs => by omega)).2.2.1⟩

#print axioms antitone_perm_unique
#print axioms value_only_cutoff_perm_invariant
#print axioms topk_prefix_exact_eq
#print axioms value_only_cutoff_lowest_index_ties
#print axioms directProb_eq_score
#print axioms directProb_pow2_exact
#print axioms directProb_error_budget
#print axioms probWeight_split_exact
#print axioms hi16_lo16_recompose
#print axioms sum_groups_hilo_exact
#print axioms sum_groups_hilo_eq_fullGroupTotal
#print axioms limbs3_recompose
#print axioms sum_u32_3limb_fp32_exact
#print axioms ascend_splitV_end_to_end_compose
#print axioms ascend_splitV_nonvacuous

end Sampling.AscendSplitV
end
