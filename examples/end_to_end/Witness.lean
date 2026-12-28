import CertifiedAdaptive
import ScheduleBounds

namespace EndToEndExample
open ReusableCDF EndToEnd CertifiedAdaptive

def W (i : Nat) := if i = 0 then 0 else if i ≤ 2 then 3 else 8

theorem mono : ∀ i j, i ≤ j → j ≤ 3 → W i ≤ W j := by
  intro i j hij hj
  unfold W
  repeat first | omega | split

def grid := Limits.exactGrid W 8 3 8 (by decide) (by decide) (by decide) mono

theorem ideal : Limits.Ideal grid W 8 :=
  Limits.exact_grid_ideal W 8 3 8 (by decide) (by decide) (by decide) mono

def masses : List Mass := [⟨24,25,1⟩, ⟨0,0,0⟩, ⟨40,39,1⟩]

theorem certified : Certified masses := by
  dsimp [Certified, masses, AdaptiveCDF.Contains, AdaptiveCDF.radius]
  decide

theorem encoded (i : Nat) (hi : i ≤ 3) : massPrefix masses i = (8*W i : Nat) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with h|h|h|h <;> subst i <;> decide

-- Deliberately inexact subtraction exercises the propagated error budget.
def roundedSub (a b : Int) := a-b+1

theorem roundedSub_bound : SubBound roundedSub 1 := by
  intro a b
  dsimp [AdaptiveCDF.Contains, AdaptiveCDF.radius, roundedSub]
  omega

def center (k : Nat) : Int := (k*8 : Nat)
def error (_ : Nat) : Int := 0
def f := draw roundedSub 1 masses 8 center error

theorem initial (k : Nat) (_hk : k < 8) :
    AdaptiveCDF.Contains (AdaptiveCDF.radius (center k) (error k)) (k*8 : Nat) := by
  dsimp [AdaptiveCDF.Contains, AdaptiveCDF.radius, center, error]
  omega

-- The gap is derived from the algorithm, with no assumed gap premise.
theorem algorithm_correct : InRange 3 8 f ∧ Close grid f 0 :=
  draw_correct grid W 8 ideal masses certified rfl encoded
    roundedSub 1 roundedSub_bound center error initial

-- All eight source states, exact equality ties and a zero-weight token.
example : (List.range 8).map f = [0,0,0,2,2,2,2,2] := by decide
example : fast roundedSub 1 masses 24 0 = none := by decide
example : f 3 = 2 := by decide
example : hits f 1 8 = 0 := by decide

-- End-to-end distribution bound from the proved algorithm.
example : l1 (fun i => 8*(W (i+1)-W i)) (fun i => 8*hits f i 8) 3 ≤ 24 :=
  Nat.le_trans (l1_rng grid W 8 ideal f algorithm_correct.1 algorithm_correct.2)
    (Nat.min_le_right _ _)

example : ErrorBudget.requiredBits 100000000000000 1 = 47 := by decide
example : ErrorBudget.requiredBits 300000000000000 1 = 49 := by decide

-- A sharp open-grid obstruction to reusing the full-grid RNG bound.
example : 49*3 > 100 := by decide
example : 49*4 < 2*100 := by decide

#print axioms algorithm_correct
end EndToEndExample

namespace ExistingScheduleExample
open EndToEnd ReusableCDF
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
def plan : Schedule.Plan :=
  ⟨5,5,25,"fp32","fp32","fp32","fp32","tree","linear","scaled","last_positive",1⟩
def weights : List Nat := [33554428,1,1,2,0]
theorem covered : Schedule.certified plan weights = true := by decide +kernel
theorem normalized :
    weights.sum = Model.M*(Schedule.planDomain plan).quantum := by decide

-- The exact grid and reference are constructed from the existing certificate.
theorem distribution_proof :
    Model.M*l1
      (fun i => weights.sum*hits (fun k => ScheduleBounds.output plan weights (k+1)) i (Model.M-1))
      (fun i => (Model.M-1)*((weights.take (i+1)).sum-(weights.take i).sum)) weights.length ≤
    min (2*(Model.M*(weights.sum*(Model.M-1))))
      (weights.length*(Model.M*(weights.sum*(2*plan.budget))+2*((Model.M-1)*weights.sum))) :=
  ScheduleBounds.normalized_certificate_distribution plan weights normalized covered
#print axioms distribution_proof
end ExistingScheduleExample
