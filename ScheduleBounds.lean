import GridCover
import EndToEnd
import Specialize

/-! Bridge existing Schedule.all_coins certificates to distribution bounds.
The certificate covers the model's actual open 24-bit grid. Uniformity of the
hardware RNG and equivalence to this model remain external obligations. -/
namespace ScheduleBounds
open ReusableCDF EndToEnd
set_option autoImplicit false

def output (p : Schedule.Plan) (xs : List Nat) (k : Nat) :=
  (Schedule.simulate p ⟨xs,k⟩).observed

theorem certified_contract (p : Schedule.Plan) (xs : List Nat)
    (g : Grid xs.length Model.M)
    (cuts : ∀ j, g.cut j = SamplingSearch.cut (Schedule.planDomain p) xs j)
    (ok : Schedule.certified p xs = true) :
    (∀ k, 0 < k → k < Model.M → output p xs k < xs.length) ∧
    OpenClose g (output p xs) p.budget ∧
    (∀ k, 0 < k → k < Model.M → 0 < xs[output p xs k]?.getD 0) := by
  have h := Schedule.all_coins p xs ok
  have support : ∀ k, 0 < k → k < Model.M → 0 < xs[output p xs k]?.getD 0 :=
    fun k hk hm => (h k hk hm).1
  refine ⟨?_, ?_, support⟩
  · intro k hk hm
    have pos := support k hk hm
    apply Classical.byContradiction; intro bad
    have none : xs[output p xs k]? = none := by simp [Nat.not_lt.mp bad]
    rw [none] at pos
    simp at pos
  · intro k hk hm
    have bound := (h k hk hm).2
    change SamplingSearch.gap (Schedule.planDomain p) xs k (output p xs k) ≤ p.budget at bound
    dsimp [SamplingSearch.gap] at bound
    rw [cuts, cuts]
    omega

theorem certified_mismatch (p : Schedule.Plan) (xs : List Nat)
    (g : Grid xs.length Model.M)
    (cuts : ∀ j, g.cut j = SamplingSearch.cut (Schedule.planDomain p) xs j)
    (ok : Schedule.certified p xs = true) (reference : Nat → Nat)
    (valid : ∀ k, 0 < k → k < Model.M → reference k < xs.length)
    (exact : OpenClose g reference 0) :
    disagreements (fun k => output p xs (k+1)) (fun k => reference (k+1)) (Model.M-1) ≤
      min (Model.M-1) (2*p.budget*(xs.length-1)) := by
  have c := certified_contract p xs g cuts ok
  exact open_mismatch g _ _ c.1 valid c.2.1 exact

theorem certified_distribution (p : Schedule.Plan) (xs : List Nat)
    (g : Grid xs.length Model.M)
    (cuts : ∀ j, g.cut j = SamplingSearch.cut (Schedule.planDomain p) xs j)
    (ok : Schedule.certified p xs = true)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (reference : Nat → Nat)
    (valid : ∀ k, 0 < k → k < Model.M → reference k < xs.length)
    (exact : OpenClose g reference 0) :
    Model.M*l1 (fun i => D*hits (fun k => output p xs (k+1)) i (Model.M-1))
      (fun i => (Model.M-1)*(W (i+1)-W i)) xs.length ≤
    min (2*(Model.M*(D*(Model.M-1))))
      (xs.length*(Model.M*(D*(2*p.budget))+2*((Model.M-1)*D))) := by
  have c := certified_contract p xs g cuts ok
  exact open_l1_total g W D ideal (by decide) _ _ c.1 valid c.2.1 exact

theorem prefix_mono (xs : List Nat) (i j : Nat) (h : i ≤ j) :
    (xs.take i).sum ≤ (xs.take j).sum := by
  induction xs generalizing i j with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simpa using Nat.add_le_add_left (ih i j (by omega)) a

/-- A concrete grid for the existing Schedule weight representation. -/
def rowGrid (c : SamplingSearch.Domain) (xs : List Nat)
    (normalized : xs.sum = Model.M*c.quantum) : Grid xs.length Model.M where
  cut := SamplingSearch.cut c xs
  zero := by
    simp only [SamplingSearch.cut, List.take_zero, List.sum_nil, Nat.zero_add]
    have hq : 0 < c.quantum := Nat.two_pow_pos _
    exact Nat.div_eq_of_lt (by omega)
  total := by
    simp only [SamplingSearch.cut, List.take_length, normalized]
    have hq : 0 < c.quantum := Nat.two_pow_pos _
    rw [show Model.M*c.quantum+c.quantum-1 = c.quantum-1+Model.M*c.quantum by omega,
      Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (show c.quantum-1 < c.quantum by omega)]
    simp
  mono := by
    intro i j hij _hj
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (prefix_mono xs i j hij) _) _)

theorem row_ideal (c : SamplingSearch.Domain) (xs : List Nat)
    (normalized : xs.sum = Model.M*c.quantum) :
    Limits.Ideal (rowGrid c xs normalized) (fun j => (xs.take j).sum) xs.sum := by
  have hq : 0 < c.quantum := Nat.two_pow_pos _
  refine ⟨?_, by simp, by simp, ?_, ?_⟩
  · rw [normalized]
    exact Nat.mul_pos (by decide) hq
  · intro i j hij _hj
    exact prefix_mono xs i j hij
  · intro j _hj
    have h := Limits.ceiling (xs.take j).sum c.quantum hq
    have lo := Nat.mul_le_mul_left Model.M h.1
    have hi := Nat.mul_lt_mul_of_pos_left h.2 (show 0 < Model.M by decide)
    simpa only [rowGrid, SamplingSearch.cut, normalized, Nat.mul_add,
      Nat.mul_assoc] using And.intro lo hi

/-- The reference is constructed, so this corollary requires neither a gap
hypothesis nor an externally supplied ideal CDF. The normalization equality
is independently checkable from the concrete row. -/
theorem normalized_certificate_distribution (p : Schedule.Plan) (xs : List Nat)
    (normalized : xs.sum = Model.M*(Schedule.planDomain p).quantum)
    (ok : Schedule.certified p xs = true) :
    Model.M*l1 (fun i => xs.sum*hits (fun k => output p xs (k+1)) i (Model.M-1))
      (fun i => (Model.M-1)*((xs.take (i+1)).sum-(xs.take i).sum)) xs.length ≤
    min (2*(Model.M*(xs.sum*(Model.M-1))))
      (xs.length*(Model.M*(xs.sum*(2*p.budget))+2*((Model.M-1)*xs.sum))) := by
  let g := rowGrid (Schedule.planDomain p) xs normalized
  let ref := fun k => Once.first g.cut k xs.length
  have ref_good (k : Nat) (hk : k < Model.M) :
      ref k < xs.length ∧ g.cut (ref k) ≤ k ∧ k < g.cut (ref k+1) := by
    apply Once.first_bounds g.cut g.zero k xs.length
    rwa [g.total]
  apply certified_distribution p xs g (by intros; rfl) ok
    (fun j => (xs.take j).sum) xs.sum (row_ideal _ xs normalized) ref
  · intro k _hk hm
    exact (ref_good k hm).1
  · intro k _hk hm
    simpa using (ref_good k hm).2

#print axioms normalized_certificate_distribution
#print axioms certified_contract
#print axioms certified_mismatch
#print axioms certified_distribution
end ScheduleBounds
