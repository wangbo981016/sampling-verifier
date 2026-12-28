import EndToEnd

/-! Exact integer forms of bit requirements, relative error, and the finite
source obstruction. No logarithms of rounded floating-point values are used. -/
namespace ErrorBudget
open ReusableCDF EndToEnd
set_option autoImplicit false

def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n-1).log2+1

theorem ceilLog2_iff (n b : Nat) : ceilLog2 n ≤ b ↔ n ≤ 2^b := by
  unfold ceilLog2
  split
  · rename_i h
    have := Nat.one_le_pow b 2 (by decide)
    omega
  · rename_i h
    have eq := Nat.log2_lt (n:=n-1) (k:=b) (by omega)
    omega

def ceilDiv (a d : Nat) := (a+d-1)/d

theorem ceilDiv_iff (a d n : Nat) (hd : 0 < d) :
    ceilDiv a d ≤ n ↔ a ≤ d*n := by
  have bounds := Limits.ceiling a d hd
  change a ≤ d*ceilDiv a d ∧ d*ceilDiv a d < a+d at bounds
  constructor
  · intro h
    exact Nat.le_trans bounds.1 (Nat.mul_le_mul_left d h)
  · intro h
    apply Classical.byContradiction; intro bad
    have := Nat.mul_le_mul_left d (show n+1 ≤ ceilDiv a d by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

/-- The exact meaning of max(0,ceil(log2(a/d))) for positive d. -/
def requiredBits (a d : Nat) := ceilLog2 (ceilDiv a d)

theorem requiredBits_iff (a d b : Nat) (hd : 0 < d) :
    requiredBits a d ≤ b ↔ a ≤ d*2^b := by
  rw [requiredBits, ceilLog2_iff, ceilDiv_iff a d _ hd]

theorem full_relative_budget {K M e : Nat} (g : Grid K M)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (f : Nat → Nat) (vf : InRange K M f) (cf : Close g f e)
    {i : Nat} (hi : i < K) (num den : Nat)
    (budget : den*(D*(2*e+1)) ≤ num*(M*(W (i+1)-W i))) :
    den*dist (D*hits f i M) (M*(W (i+1)-W i)) ≤
      num*(M*(W (i+1)-W i)) := by
  have h := Limits.one_token g W D ideal f e vf cf hi
  have scaled := Nat.mul_le_mul_left den (dist_bound h.2 h.1)
  exact Nat.le_trans scaled budget

/-- The p_min condition is w/D >= pn/pd. E is any per-token numerator
with |Q-P| <= E/M. Specialize E=2e+1 for the full grid. -/
theorem uniform_relative_budget (D w M E pn pd en ed : Nat)
    (hpd : 0 < pd) (minimum : D*pn ≤ w*pd)
    (budget : E*ed*pd ≤ en*pn*M) :
    ed*(D*E) ≤ en*(M*w) := by
  have a := Nat.mul_le_mul_left D budget
  have b := Nat.mul_le_mul_left (en*M) minimum
  have c : (ed*(D*E))*pd ≤ (en*(M*w))*pd := by
    simp only [Nat.mul_left_comm, Nat.mul_comm] at a b ⊢
    exact Nat.le_trans a b
  exact Nat.le_of_mul_le_mul_right c hpd

/-- General TV budget. L is the cross-multiplied L1 error. -/
theorem tv_budget (L K D M E num den : Nat)
    (bound : L ≤ K*(D*E)) (budget : den*(K*E) ≤ num*(2*M)) :
    den*L ≤ num*(2*(D*M)) := by
  have a := Nat.mul_le_mul_left den bound
  have b := Nat.mul_le_mul_left D budget
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a b ⊢
  exact Nat.le_trans a b

theorem mismatch_budget (N M e K num den : Nat)
    (bound : N ≤ 2*e*(K-1)) (budget : den*(2*e*(K-1)) ≤ num*M) :
    den*N ≤ num*M :=
  Nat.le_trans (Nat.mul_le_mul_left den bound) budget

/-- A positive probability from N equally likely states occupies at least one
state. Division by N>0 gives Q_i >= 1/N. -/
theorem positive_atom (n : Nat) (positive : 0 < n) : 1 ≤ n := positive

/-- Tiny P cannot satisfy the upper relative bound when the token is hit.
n is the number of source states mapped to this token, N their total. -/
theorem tiny_hit_impossible (n N D w en ed : Nat)
    (tiny : (ed+en)*N*w < ed*D) (hit : 0 < n)
    (relativeUpper : ed*D*n ≤ (ed+en)*N*w) : False := by
  have := Nat.mul_le_mul_left (ed*D) (positive_atom n hit)
  omega

/-- With epsilon<1, missing a positive token violates the lower relative bound. -/
theorem missing_impossible (N D w en ed : Nat)
    (hN : 0 < N) (hw : 0 < w) (eps : en < ed)
    (relativeLower : ed*(N*w) ≤ ed*(D*0)+en*(N*w)) : False := by
  have pos := Nat.mul_pos hN hw
  have lt := Nat.mul_lt_mul_of_pos_right eps pos
  simp only [Nat.mul_zero, Nat.zero_add] at relativeLower
  omega

/-- Combining both cases rules out *any* deterministic finite-source sampler,
including an exact floating-point implementation with gap=0. -/
theorem tiny_relative_impossible (n N D w en ed : Nat)
    (hN : 0 < N) (hw : 0 < w) (eps : en < ed)
    (tiny : (ed+en)*N*w < ed*D)
    (upper : ed*D*n ≤ ed*(N*w)+en*(N*w))
    (lower : ed*(N*w) ≤ ed*D*n+en*(N*w)) : False := by
  by_cases hz : n = 0
  · subst n
    exact missing_impossible N D w en ed hN hw eps lower
  · apply tiny_hit_impossible n N D w en ed tiny (by omega)
    simpa only [Nat.add_mul, Nat.mul_assoc] using upper

/-- Ceiling is Lipschitz in integer mass units. This converts a proved physical
boundary error delta=a/d to e=ceil(M*a/d). -/
theorem ceiling_lipschitz (A B d e ca cb : Nat) (_hd : 0 < d)
    (ha : A ≤ d*ca ∧ d*ca < A+d)
    (hb : B ≤ d*cb ∧ d*cb < B+d)
    (near : A ≤ B+d*e ∧ B ≤ A+d*e) :
    ca ≤ cb+e ∧ cb ≤ ca+e := by
  constructor
  · apply Classical.byContradiction; intro bad
    have := Nat.mul_le_mul_left d (show cb+e+1 ≤ ca by omega)
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega
  · apply Classical.byContradiction; intro bad
    have := Nat.mul_le_mul_left d (show ca+e+1 ≤ cb by omega)
    simp only [Nat.mul_add, Nat.mul_one] at this
    omega

/-- If |A-B| <= M*a, choose ceil(M*a/d) grid cells. Both masses must be
expressed with the SAME denominator d and normalization. -/
theorem physical_to_grid (A B M a d ca cb : Nat) (hd : 0 < d)
    (ha : A ≤ d*ca ∧ d*ca < A+d)
    (hb : B ≤ d*cb ∧ d*cb < B+d)
    (near : A ≤ B+M*a ∧ B ≤ A+M*a) :
    ca ≤ cb+ceilDiv (M*a) d ∧ cb ≤ ca+ceilDiv (M*a) d := by
  have cover : M*a ≤ d*ceilDiv (M*a) d := (Limits.ceiling (M*a) d hd).1
  exact ceiling_lipschitz A B d _ ca cb hd ha hb
    ⟨by omega, by omega⟩

theorem relative_bits_sufficient {K e b : Nat} (g : Grid K (2^b))
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (f : Nat → Nat) (vf : InRange K (2^b) f) (cf : Close g f e)
    {i : Nat} (hi : i < K) (pn pd en ed : Nat)
    (hpd : 0 < pd) (hen : 0 < en) (hpn : 0 < pn)
    (minimum : D*pn ≤ (W (i+1)-W i)*pd)
    (bits : requiredBits ((2*e+1)*ed*pd) (en*pn) ≤ b) :
    ed*dist (D*hits f i (2^b)) ((2^b)*(W (i+1)-W i)) ≤
      en*((2^b)*(W (i+1)-W i)) := by
  have budget := (requiredBits_iff _ _ _ (Nat.mul_pos hen hpn)).mp bits
  apply full_relative_budget g W D ideal f vf cf hi en ed
  exact uniform_relative_budget D _ _ _ pn pd en ed hpd minimum
    (by simpa only [Nat.mul_assoc] using budget)

theorem tv_bits_sufficient {K e b : Nat} (g : Grid K (2^b))
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (f : Nat → Nat) (vf : InRange K (2^b) f) (cf : Close g f e)
    (num den : Nat) (positive : 0 < num)
    (bits : requiredBits (den*(K*(2*e+1))) (2*num) ≤ b) :
    den*l1 (fun i => (2^b)*(W (i+1)-W i)) (fun i => D*hits f i (2^b)) K ≤
      num*(2*(D*(2^b))) := by
  have bound := Nat.le_trans (l1_end_to_end g W D ideal f vf cf) (Nat.min_le_right _ _)
  apply tv_budget _ K D (2^b) (2*e+1) num den bound
  have budget := (requiredBits_iff _ _ _ (Nat.mul_pos (by decide) positive)).mp bits
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using budget

theorem mismatch_bits_sufficient {K e b : Nat} (g : Grid K (2^b))
    (f h : Nat → Nat) (vf : InRange K (2^b) f) (vh : InRange K (2^b) h)
    (cf : Close g f e) (ch : Close g h 0) (num den : Nat) (positive : 0 < num)
    (bits : requiredBits (den*(2*e*(K-1))) num ≤ b) :
    den*disagreements f h (2^b) ≤ num*(2^b) := by
  apply mismatch_budget _ (2^b) e K num den
    (Nat.le_trans (mismatch_bound g f h vf vh cf ch) (Nat.min_le_right _ _))
  exact (requiredBits_iff _ _ _ positive).mp bits

theorem shifted_bits_iff (a d b : Nat) (hd : 0 < d) :
    requiredBits (a+d) d ≤ b ↔ a ≤ d*(2^b-1) := by
  rw [requiredBits_iff _ _ _ hd]
  have pos := Nat.one_le_pow b 2 (by decide)
  have split : d*(2^b) = d*(2^b-1)+d := by
    have eq : 2^b = (2^b-1)+1 := by omega
    calc
      d*(2^b) = d*((2^b-1)+1) := congrArg (d*·) eq
      _ = d*(2^b-1)+d := by rw [Nat.mul_add, Nat.mul_one]
  omega

theorem open_relative_budget {K M e : Nat} (g : Grid K M)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (hM : 1 < M) (f h : Nat → Nat)
    (vf : ∀ k, 0 < k → k < M → f k < K)
    (vh : ∀ k, 0 < k → k < M → h k < K)
    (cf : OpenClose g f e) (ch : OpenClose g h 0)
    {i : Nat} (hi : i < K) (num den : Nat)
    (budget : den*(M*(D*(2*e))+2*((M-1)*D)) ≤
      num*(M*((M-1)*(W (i+1)-W i)))) :
    den*(M*dist (D*hits (fun k => f (k+1)) i (M-1))
      ((M-1)*(W (i+1)-W i))) ≤ num*(M*((M-1)*(W (i+1)-W i))) :=
  Nat.le_trans (Nat.mul_le_mul_left den
    (Nat.le_of_lt (open_token_total g W D ideal hM f h vf vh cf ch hi))) budget

/-- Per-boundary physical error implies a global gap, provided the sampler's
actual comparisons cross these approximate cuts. No monotonicity of f. -/
theorem physical_scan {K M : Nat} (g : Grid K M) (f approx A B : Nat → Nat)
    (a d : Nat) (hd : 0 < d) (valid : InRange K M f)
    (exactCuts : ∀ j, j ≤ K → A j ≤ d*g.cut j ∧ d*g.cut j < A j+d)
    (approxCuts : ∀ j, j ≤ K → B j ≤ d*approx j ∧ d*approx j < B j+d)
    (error : ∀ j, j ≤ K → A j ≤ B j+M*a ∧ B j ≤ A j+M*a)
    (crosses : ∀ k, k < M → approx (f k) ≤ k ∧ k < approx (f k+1)) :
    Close g f (ceilDiv (M*a) d) := by
  apply Limits.from_scan g f approx _ valid
  · intro j hj
    exact physical_to_grid _ _ M a d _ _ hd (exactCuts j hj) (approxCuts j hj) (error j hj)
  · exact crosses

#print axioms relative_bits_sufficient
#print axioms tv_bits_sufficient
#print axioms mismatch_bits_sufficient
#print axioms open_relative_budget
#print axioms physical_scan
#print axioms requiredBits_iff
#print axioms uniform_relative_budget
#print axioms tiny_relative_impossible
#print axioms physical_to_grid
end ErrorBudget
