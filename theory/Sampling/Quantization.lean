module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Fixed-point weight quantization and binary32 unit representations.
Bounds the total-variation error introduced solely by quantizing normalized
probabilities to 31-bit integer weights capped at `2^31 - 1`. -/
namespace Sampling.Quantization
open Finset

def scale : ℝ := 2147483648
noncomputable def w (x : ℝ) : ℝ := min (↑⌊scale * x⌋₊) (scale - 1)

/-- Every finite nonnegative binary32 value in `[0, 1]` has an exact integer
encoding in units of `2^(-149)` (subnormals and smallest normals share shift 0). -/
def Binary32Unit (u : Nat) : Prop :=
  u ≤ 2 ^ 149 ∧ ∃ m e : Nat, m < 2 ^ 24 ∧ (e = 0 ∨ 2 ^ 23 ≤ m) ∧ u = m * 2 ^ e

theorem predecessor {u : Nat} (h : Binary32Unit u) :
    u = 2 ^ 149 ∨ u ≤ 2 ^ 149 - 2 ^ 125 := by
  obtain ⟨hu, m, e, hm, h0, eq⟩ := h
  by_cases lo : e ≤ 125
  · have cap := Nat.mul_le_mul (show m ≤ 2 ^ 24 - 1 by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) lo)
    right
    omega
  · have lower := Nat.mul_le_mul (show 2 ^ 23 ≤ m by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 126 ≤ e))
    left
    omega

/-- Exact integer quantized weight `min (u / 2^118) (2^31 - 1)` from binary32 units. -/
def units (u : Nat) : Nat := min (u / 2 ^ 118) (2 ^ 31 - 1)

/-- Exact real probability represented by `u` units of `2^(-149)`. -/
noncomputable def val (u : Nat) : ℝ := (u : ℝ) / (2 ^ 149 : ℝ)

theorem units_pos_iff {u : Nat} (h : Binary32Unit u) :
    units u > 0 ↔ u ≥ 2 ^ 118 := by
  have _ := h.1
  unfold units
  omega

theorem unit_loss {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ w x ∧ w x ≤ scale * x ∧ scale * x ≤ w x + 1 := by
  have hm : 1 ≤ scale := by unfold scale; norm_num
  have h := Nat.floor_le (mul_nonneg (show 0 ≤ scale by linarith) hx)
  have ht := Nat.lt_floor_add_one (scale * x)
  unfold w
  refine ⟨le_min (by positivity) (by linarith), (min_le_left _ _).trans h, ?_⟩
  rcases min_choice (↑⌊scale * x⌋₊ : ℝ) (scale - 1) with he | he
  · rw [he]; exact ht.le
  · rw [he]; nlinarith

theorem mass_error {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset (Fin n)) :
    0 ≤ ∑ i ∈ s, w (p i) ∧
    ∑ i ∈ s, w (p i) ≤ scale * ∑ i ∈ s, p i ∧
    scale * ∑ i ∈ s, p i ≤ (∑ i ∈ s, w (p i)) + (n : ℝ) := by
  have hw := fun i => unit_loss (hp i).1 (hp i).2
  rw [Finset.mul_sum]
  refine ⟨sum_nonneg (fun i _ => (hw i).1), sum_le_sum (fun i _ => (hw i).2.1), ?_⟩
  have hi := Finset.sum_le_sum (s := s) (f := fun i => scale * p i)
    (g := fun i => w (p i) + 1) (fun i _ => (hw i).2.2)
  rw [sum_add_distrib] at hi
  have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hc' : (s.card : ℝ) ≤ n := by exact_mod_cast hc
  simp only [sum_const, nsmul_eq_mul, mul_one] at hi
  linarith

/-- Total variation error of fixed-point quantization on any normalized input row. -/
theorem tv {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (one : ∑ i, p i = 1) (small : (n : ℝ) < scale) :
    0 < ∑ i, w (p i) ∧ ∀ s : Finset (Fin n),
      |(∑ i ∈ s, w (p i)) / (∑ i, w (p i)) - ∑ i ∈ s, p i| ≤ (n : ℝ) / scale := by
  obtain ⟨_, hi, lo⟩ := mass_error p hp univ
  rw [one, mul_one] at lo hi
  have hz : 0 < ∑ i, w (p i) := by linarith
  have hm : 0 < scale := hz.trans_le hi
  have lb (s : Finset (Fin n)) :
      (∑ i ∈ s, p i) - (n : ℝ) / scale ≤ (∑ i ∈ s, w (p i)) / (∑ i, w (p i)) := by
    obtain ⟨nonneg, _, lower⟩ := mass_error p hp s
    apply le_trans _ (div_le_div_of_nonneg_left nonneg hz hi)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]
    linarith
  refine ⟨hz, fun s => abs_le.mpr ⟨by linarith [lb s], ?_⟩⟩
  have cs := Finset.subset_univ s
  have hp' := Finset.sum_sdiff (f := p) cs
  have hw' := Finset.sum_sdiff (f := fun i => w (p i)) cs
  have add := congrArg (fun a => a / (∑ i, w (p i))) hw'
  rw [add_div, div_self hz.ne'] at add
  linarith [lb (univ \ s)]

#print axioms predecessor
#print axioms units_pos_iff
#print axioms tv
end Sampling.Quantization
end
