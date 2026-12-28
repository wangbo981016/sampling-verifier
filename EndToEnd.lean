import AdaptiveCDF

/-! Finite-state end-to-end error bounds, with no monotonicity requirement
on the implementation. K is the number of active (positive-weight) ranks.
Zero-weight IDs are excluded by the support contract and may be restored by
an injective label map. All probability bounds are integer cross-products. -/
namespace EndToEnd
open ReusableCDF
set_option autoImplicit false

def sumN (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN a n + a n

def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + if p n then 1 else 0

theorem sum_mono {a b : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → a i ≤ b i) : sumN a n ≤ sumN b n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sum_const (c n : Nat) : sumN (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN, ih, Nat.succ_mul]

theorem sum_add (a b : Nat → Nat) (n : Nat) :
    sumN (fun i => a i + b i) n = sumN a n + sumN b n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih]; omega

theorem sum_mul (c : Nat) (a : Nat → Nat) (n : Nat) :
    sumN (fun i => c*a i) n = c*sumN a n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp [sumN, ih, Nat.mul_add]

theorem sum_swap (a : Nat → Nat → Nat) (m n : Nat) :
    sumN (fun i => sumN (a i) n) m =
      sumN (fun j => sumN (fun i => a i j) m) n := by
  induction m with
  | zero => simp [sumN]; exact (sum_const 0 n).symm
  | succ m ih =>
    simp only [sumN, ih]
    exact (sum_add (fun j => sumN (fun i => a i j) m) (a m) n).symm

theorem count_mono {p q : Nat → Bool} {n : Nat}
    (h : ∀ k, k < n → p k = true → q k = true) : count p n ≤ count q n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have prev := ih (fun k hk => h k (by omega))
    have now := h n (by omega)
    simp only [count]
    split <;> split <;> simp_all <;> omega

theorem count_le (p : Nat → Bool) (n : Nat) : count p n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => simp only [count]; split <;> omega

theorem count_as_sum (p : Nat → Bool) (n : Nat) :
    count p n = sumN (fun i => if p i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count, sumN, ih]

theorem sum_positive {a : Nat → Nat} {j n : Nat} (hj : j < n) (h : 1 ≤ a j) :
    1 ≤ sumN a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumN]
    by_cases eq : j = n
    · subst j; omega
    · have := ih (by omega); omega

def disagreements (f h : Nat → Nat) (m : Nat) :=
  count (fun k => decide (f k ≠ h k)) m

def crossing (f h : Nat → Nat) (j k : Nat) : Bool :=
  decide ((f k < j ∧ j ≤ h k) ∨ (h k < j ∧ j ≤ f k))

theorem mismatch_crosses {K : Nat} (f h : Nat → Nat) {k : Nat}
    (vf : f k < K) (vh : h k < K) :
    (if f k ≠ h k then 1 else 0) ≤
      sumN (fun j => if crossing f h (j+1) k then 1 else 0) (K-1) := by
  by_cases eq : f k = h k
  · simp [eq]
  · have one : (if f k ≠ h k then 1 else 0) = (1:Nat) := by
      split <;> simp_all
    rw [one]
    rcases Nat.lt_or_gt_of_ne eq with lt | gt
    · apply sum_positive (j:=f k) (by omega)
      have hc : crossing f h (f k+1) k = true := by
        simp only [crossing, decide_eq_true_eq]; omega
      simp [hc]
    · apply sum_positive (j:=h k) (by omega)
      have hc : crossing f h (h k+1) k = true := by
        simp only [crossing, decide_eq_true_eq]; omega
      simp [hc]

theorem count_band (c e m : Nat) :
    count (fun k => decide (c-e ≤ k ∧ k < c+e)) m ≤ 2*e := by
  have exactCount : ∀ n, count (fun k => decide (c-e ≤ k ∧ k < c+e)) n =
      min n (c+e) - min n (c-e) := by
    intro n
    induction n with
    | zero => simp [count]
    | succ n ih =>
      simp only [count, ih]
      split <;> simp_all only [decide_eq_true_eq]
      all_goals omega
  rw [exactCount]
  omega

theorem crossing_band {K M e : Nat} (g : Grid K M) (f h : Nat → Nat)
    (vf : InRange K M f) (vh : InRange K M h)
    (cf : Close g f e) (ch : Close g h 0)
    {j k : Nat} (hj : j ≤ K) (hk : k < M)
    (cross : crossing f h j k = true) :
    g.cut j - e ≤ k ∧ k < g.cut j + e := by
  have a := cf k hk
  have b := ch k hk
  simp only [Nat.add_zero] at b
  simp only [crossing, decide_eq_true_eq] at cross
  rcases cross with ⟨fj,jh⟩ | ⟨hj',jf⟩
  · have x := g.mono (show f k+1 ≤ j by omega) hj
    have y := g.mono jh (Nat.le_of_lt (vh k hk))
    omega
  · have x := g.mono (show h k+1 ≤ j by omega) hj
    have y := g.mono jf (Nat.le_of_lt (vf k hk))
    omega

/-- Mismatch upper bound. Neither f nor h is assumed monotone. -/
theorem mismatch_bound {K M e : Nat} (g : Grid K M) (f h : Nat → Nat)
    (vf : InRange K M f) (vh : InRange K M h)
    (cf : Close g f e) (ch : Close g h 0) :
    disagreements f h M ≤ min M (2*e*(K-1)) := by
  have per : ∀ j, j < K-1 → count (crossing f h (j+1)) M ≤ 2*e := by
    intro j hj
    exact Nat.le_trans (count_mono (fun k hk hc =>
      by simpa using crossing_band g f h vf vh cf ch (by omega) hk hc))
      (count_band (g.cut (j+1)) e M)
  have point := sum_mono (n:=M) (fun k hk =>
    mismatch_crosses f h (vf k hk) (vh k hk))
  have swap := sum_swap
    (fun k j => if crossing f h (j+1) k then 1 else 0) M (K-1)
  have cp : sumN (fun k => if f k ≠ h k then 1 else 0) M = disagreements f h M := by
    simp [disagreements, count_as_sum]
  rw [cp] at point
  rw [swap] at point
  have upper := sum_mono per
  simp only [count_as_sum] at upper
  rw [sum_const] at upper
  apply Nat.le_min.mpr
  refine ⟨count_le _ _, ?_⟩
  exact Nat.le_trans point (by simpa [Nat.mul_comm] using upper)

/-- Per-token implementation error in counts, combined with the exact-grid law. -/
theorem token_implementation {K M e : Nat} (g : Grid K M) (f h : Nat → Nat)
    (vf : InRange K M f) (vh : InRange K M h)
    (cf : Close g f e) (ch : Close g h 0) {i : Nat} (hi : i < K) :
    hits f i M ≤ hits h i M + 2*e ∧ hits h i M ≤ hits f i M + 2*e := by
  have a := token_bound g f e vf cf hi
  have b := token_bound g h 0 vh ch hi
  dsimp only at a b
  omega

/-- Strict quantization error |D*Gcount-M*weight| < D, including zero weights. -/
theorem token_quantization {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (h : Nat → Nat)
    (vh : InRange K M h) (ch : Close g h 0) {i : Nat} (hi : i < K) :
    D * hits h i M < M*(W (i+1)-W i) + D ∧
    M*(W (i+1)-W i) < D * hits h i M + D := by
  obtain ⟨hD,h0,hK,mono,bounds⟩ := ideal
  have tb := token_bound g h 0 vh ch hi
  have b0 := bounds i (by omega)
  have b1 := bounds (i+1) hi
  have c := g.mono (Nat.le_succ i) hi
  have w := mono i (i+1) (by omega) hi
  have hc : hits h i M = g.cut (i+1)-g.cut i := by dsimp only at tb; omega
  rw [hc, Nat.mul_sub, Nat.mul_sub]
  have mc := Nat.mul_le_mul_left D c
  have mw := Nat.mul_le_mul_left M w
  omega

def dist (a b : Nat) : Nat := (a-b)+(b-a)

theorem dist_triangle (a b c : Nat) : dist a c ≤ dist a b + dist b c := by
  unfold dist; omega

theorem dist_add (a b x y : Nat) : dist (a+x) (b+y) ≤ dist a b + dist x y := by
  unfold dist; omega

theorem dist_bound {a b e : Nat} (ha : a ≤ b+e) (hb : b ≤ a+e) :
    dist a b ≤ e := by unfold dist; omega

theorem dist_scale (c a b : Nat) : dist (c*a) (c*b) = c*dist a b := by
  simp only [dist, Nat.mul_sub, Nat.mul_add]

def l1 (a b : Nat → Nat) (n : Nat) := sumN (fun i => dist (a i) (b i)) n

theorem l1_triangle (a b c : Nat → Nat) (n : Nat) :
    l1 a c n ≤ l1 a b n + l1 b c n := by
  exact Nat.le_trans (sum_mono (fun i _ => dist_triangle (a i) (b i) (c i)))
    (by rw [sum_add]; exact Nat.le_refl _)

theorem l1_cap (a b : Nat → Nat) (n : Nat) :
    l1 a b n ≤ sumN a n + sumN b n := by
  apply Nat.le_trans (sum_mono (fun i _ => show dist (a i) (b i) ≤ a i+b i by
    unfold dist; omega))
  rw [sum_add]
  exact Nat.le_refl _

def indicator (a i : Nat) : Nat := if a = i then 1 else 0

theorem sum_indicator {a n : Nat} (ha : a < n) :
    sumN (indicator a) n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : a = n
    · have zeros : sumN (indicator a) n = 0 := by
        have := sum_mono (a:=indicator a) (b:=fun _ => 0) (n:=n)
          (by intro i hi; simp only [indicator]; split <;> omega)
        rw [sum_const] at this; omega
      rw [sumN, zeros]
      simp [indicator, eq]
    · have old := ih (by omega)
      simp [sumN, old, indicator, eq]

theorem hits_total {K m : Nat} (f : Nat → Nat)
    (valid : ∀ k, k < m → f k < K) :
    sumN (fun i => hits f i m) K = m := by
  induction m with
  | zero =>
    simp only [hits]
    exact (sum_const 0 K).trans (by simp)
  | succ m ih =>
    have prev := ih (fun k hk => valid k (by omega))
    have row := sum_indicator (valid m (by omega))
    have h : (fun i => hits f i (m+1)) =
      (fun i => hits f i m + indicator (f m) i) := rfl
    rw [h, sum_add, prev, row]

theorem coupling {K m : Nat} (f h : Nat → Nat)
    (vf : ∀ k, k < m → f k < K) (vh : ∀ k, k < m → h k < K) :
    l1 (fun i => hits f i m) (fun i => hits h i m) K ≤
      2*disagreements f h m := by
  induction m with
  | zero =>
    simp only [l1, hits, dist, Nat.sub_self, Nat.add_zero, disagreements, count]
    rw [sum_const]; omega
  | succ m ih =>
    have prev := ih (fun k hk => vf k (by omega)) (fun k hk => vh k (by omega))
    have now : l1 (indicator (f m)) (indicator (h m)) K ≤
        2*(if f m ≠ h m then 1 else 0) := by
      by_cases eq : f m = h m
      · simp only [eq, l1, dist, Nat.sub_self, Nat.add_zero]
        rw [sum_const]; simp
      · have cap := l1_cap (indicator (f m)) (indicator (h m)) K
        rw [sum_indicator (vf m (by omega)), sum_indicator (vh m (by omega))] at cap
        simpa [eq] using cap
    have add := sum_mono (n:=K) (fun i _ => dist_add
      (hits f i m) (hits h i m) (indicator (f m) i) (indicator (h m) i))
    rw [sum_add] at add
    have ihits (x : Nat → Nat) : (fun i => hits x i (m+1)) =
        (fun i => hits x i m + indicator (x m) i) := rfl
    unfold l1 at *
    rw [ihits f, ihits h]
    simp only [disagreements, count, decide_eq_true_eq] at *
    omega

theorem l1_implementation {K M e : Nat} (g : Grid K M) (f h : Nat → Nat)
    (vf : InRange K M f) (vh : InRange K M h)
    (cf : Close g f e) (ch : Close g h 0) :
    l1 (fun i => hits f i M) (fun i => hits h i M) K ≤
      min (2*M) (min (K*(2*e)) (2*(2*e*(K-1)))) := by
  have cap := l1_cap (fun i => hits f i M) (fun i => hits h i M) K
  rw [hits_total f vf, hits_total h vh] at cap
  have per := sum_mono (n:=K) (fun i hi => dist_bound
    (token_implementation g f h vf vh cf ch hi).1
    (token_implementation g f h vf vh cf ch hi).2)
  rw [sum_const] at per
  change l1 (fun i => hits f i M) (fun i => hits h i M) K ≤ K*(2*e) at per
  have couple := coupling f h vf vh
  have mismatch := mismatch_bound g f h vf vh cf ch
  omega

theorem weights_total {K : Nat} (W : Nat → Nat) (zero : W 0 = 0)
    (mono : ∀ i j, i ≤ j → j ≤ K → W i ≤ W j) :
    sumN (fun i => W (i+1)-W i) K = W K := by
  have aux : ∀ n, n ≤ K → sumN (fun i => W (i+1)-W i) n = W n := by
    intro n
    induction n with
    | zero => simp [sumN, zero]
    | succ n ih =>
      have m := mono n (n+1) (by omega)
      intro hn
      have := m hn
      rw [sumN, ih (by omega)]
      omega
  exact aux K (by omega)

/-- Twice TV(P,Q), multiplied by D*M. K is the active support size. -/
theorem l1_end_to_end {K M e : Nat} (g : Grid K M)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (f : Nat → Nat) (vf : InRange K M f) (cf : Close g f e) :
    l1 (fun i => M*(W (i+1)-W i)) (fun i => D*hits f i M) K ≤
      min (2*(D*M)) (K*(D*(2*e+1))) := by
  have per := sum_mono (n:=K) (fun i hi => dist_bound
    (Limits.one_token g W D ideal f e vf cf hi).1
    (Limits.one_token g W D ideal f e vf cf hi).2)
  rw [sum_const] at per
  have cap := l1_cap (fun i => M*(W (i+1)-W i)) (fun i => D*hits f i M) K
  rw [sum_mul, sum_mul, hits_total f vf, weights_total W ideal.2.1 ideal.2.2.2.1,
    ideal.2.2.1] at cap
  apply Nat.le_min.mpr
  constructor
  · rw [Nat.mul_comm M D] at cap
    omega
  · exact per

/-- RNG-only TV bound, with strict per-token quantization proved above. -/
theorem l1_rng {K M : Nat} (g : Grid K M)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (h : Nat → Nat) (vh : InRange K M h) (ch : Close g h 0) :
    l1 (fun i => M*(W (i+1)-W i)) (fun i => D*hits h i M) K ≤
      min (2*(D*M)) (K*D) := by
  simpa using l1_end_to_end g W D ideal h vh ch

/-- Endpoint removal reindexes the open grid to 0..M-2. -/
def openGrid {K M : Nat} (g : Grid K M) : Grid K (M-1) where
  cut := fun j => g.cut j - 1
  zero := by rw [g.zero]
  total := by rw [g.total]
  mono := by
    intro i j hij hj
    exact Nat.sub_le_sub_right (g.mono hij hj) 1

def OpenClose {K M : Nat} (g : Grid K M) (f : Nat → Nat) (e : Nat) :=
  ∀ k, 0 < k → k < M → g.cut (f k) ≤ k+e ∧ k < g.cut (f k+1)+e

theorem open_close {K M e : Nat} (g : Grid K M) (f : Nat → Nat)
    (h : OpenClose g f e) :
    Close (openGrid g) (fun k => f (k+1)) e := by
  intro k hk
  have := h (k+1) (by omega) (by omega)
  dsimp [openGrid]
  omega

theorem open_valid {K M : Nat} (f : Nat → Nat)
    (h : ∀ k, 0 < k → k < M → f k < K) :
    InRange K (M-1) (fun k => f (k+1)) := by
  intro k hk
  exact h _ (by omega) (by omega)

theorem open_mismatch {K M e : Nat} (g : Grid K M) (f h : Nat → Nat)
    (vf : ∀ k, 0 < k → k < M → f k < K)
    (vh : ∀ k, 0 < k → k < M → h k < K)
    (cf : OpenClose g f e) (ch : OpenClose g h 0) :
    disagreements (fun k => f (k+1)) (fun k => h (k+1)) (M-1) ≤
      min (M-1) (2*e*(K-1)) :=
  mismatch_bound (openGrid g) _ _ (open_valid f vf) (open_valid h vh)
    (open_close g f cf) (open_close g h ch)

/-- Open-grid prefix discrepancy is at most 1/M, and strictly below 1/M
on its upper side. This yields a strict 2/M interval error. -/
theorem open_prefix {M D A c : Nat} (hM : 1 < M) (hD : 0 < D)
    (hc : c ≤ M) (lo : A ≤ D*c) (hi : D*c < A+D) :
    (M-1)*A ≤ M*(D*(c-1)) + (M-1)*D ∧
    M*(D*(c-1)) < (M-1)*A + (M-1)*D := by
  by_cases zero : c = 0
  · subst c
    simp only [Nat.mul_zero] at lo
    have : A = 0 := by omega
    subst A
    simp
    exact Nat.mul_pos (by omega) hD
  · have split : D*c = D*(c-1)+D := by
      have : c = (c-1)+1 := by omega
      calc
        D*c = D*((c-1)+1) := congrArg (D*·) this
        _ = D*(c-1)+D := by rw [Nat.mul_add, Nat.mul_one]
    have vlo : D*(c-1) < A := by omega
    have vhi : A ≤ D*(c-1)+D := by omega
    have mlo := Nat.mul_lt_mul_of_pos_left vlo (show 0 < M-1 by omega)
    have mhi := Nat.mul_le_mul_left (M-1) vhi
    rw [Nat.mul_add] at mhi
    have expand : M*(D*(c-1)) = (M-1)*(D*(c-1))+D*(c-1) := by
      have : M = (M-1)+1 := by omega
      calc
        M*(D*(c-1)) = ((M-1)+1)*(D*(c-1)) := congrArg (· * (D*(c-1))) this
        _ = (M-1)*(D*(c-1))+D*(c-1) := by rw [Nat.add_mul, Nat.one_mul]
    have vc : D*(c-1) ≤ D*(M-1) :=
      Nat.mul_le_mul_left D (by omega)
    constructor
    · rw [expand]
      omega
    · rw [expand]
      rw [Nat.mul_comm D (M-1)] at vc
      omega

theorem interval_error {x0 x1 y0 y1 E : Nat}
    (xm : x0 ≤ x1) (ym : y0 ≤ y1)
    (a : y0 ≤ x0+E ∧ x0 < y0+E)
    (b : y1 ≤ x1+E ∧ x1 < y1+E) :
    dist (x1-x0) (y1-y0) < 2*E := by
  unfold dist
  omega

theorem open_token_rng {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (hM : 1 < M) (h : Nat → Nat)
    (vh : ∀ k, 0 < k → k < M → h k < K) (ch : OpenClose g h 0)
    {i : Nat} (hi : i < K) :
    M*dist (D*hits (fun k => h (k+1)) i (M-1)) ((M-1)*(W (i+1)-W i))
      < 2*((M-1)*D) := by
  obtain ⟨hD,h0,hK,mono,bounds⟩ := ideal
  have c0 := g.mono (show i ≤ K by omega) (Nat.le_refl _)
  have c1 := g.mono hi (Nat.le_refl _)
  rw [g.total] at c0 c1
  have a := open_prefix hM hD c0 (bounds i (by omega)).1 (bounds i (by omega)).2
  have b := open_prefix hM hD c1 (bounds (i+1) hi).1 (bounds (i+1) hi).2
  have tb := token_bound (openGrid g) (fun k => h (k+1)) 0
    (open_valid h vh) (open_close g h ch) hi
  have eq : hits (fun k => h (k+1)) i (M-1) =
      (g.cut (i+1)-1) - (g.cut i-1) := by
    dsimp [openGrid] at tb; omega
  have xm := Nat.mul_le_mul_left M (Nat.mul_le_mul_left D
    (Nat.sub_le_sub_right (g.mono (Nat.le_succ i) hi) 1))
  have ym := Nat.mul_le_mul_left (M-1) (Nat.mul_le_mul_left M
    (mono i (i+1) (by omega) hi))
  simp only [Nat.succ_eq_add_one] at xm
  have z := interval_error xm ym a b
  rw [eq]
  simpa only [dist, Nat.mul_sub, Nat.mul_add, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] using z

/-- Open-grid implementation error has denominator M-1. -/
theorem open_token_implementation {K M e : Nat} (g : Grid K M) (f h : Nat → Nat)
    (vf : ∀ k, 0 < k → k < M → f k < K)
    (vh : ∀ k, 0 < k → k < M → h k < K)
    (cf : OpenClose g f e) (ch : OpenClose g h 0) {i : Nat} (hi : i < K) :
    dist (hits (fun k => f (k+1)) i (M-1))
      (hits (fun k => h (k+1)) i (M-1)) ≤ 2*e := by
  have b := token_implementation (openGrid g) _ _ (open_valid f vf)
    (open_valid h vh) (open_close g f cf) (open_close g h ch) hi
  exact dist_bound b.1 b.2

/-- Cross-multiplied open-grid total error, strictly below
2e/(M-1) + 2/M. The exact reference h can be constructed by exact search. -/
theorem open_token_total {K M e : Nat} (g : Grid K M)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (hM : 1 < M) (f h : Nat → Nat)
    (vf : ∀ k, 0 < k → k < M → f k < K)
    (vh : ∀ k, 0 < k → k < M → h k < K)
    (cf : OpenClose g f e) (ch : OpenClose g h 0) {i : Nat} (hi : i < K) :
    M*dist (D*hits (fun k => f (k+1)) i (M-1))
      ((M-1)*(W (i+1)-W i)) < M*(D*(2*e)) + 2*((M-1)*D) := by
  have imp := open_token_implementation g f h vf vh cf ch hi
  have imp' := Nat.mul_le_mul_left M (Nat.mul_le_mul_left D imp)
  have rng := open_token_rng g W D ideal hM h vh ch hi
  have tri := Nat.mul_le_mul_left M (dist_triangle
    (D*hits (fun k => f (k+1)) i (M-1))
    (D*hits (fun k => h (k+1)) i (M-1)) ((M-1)*(W (i+1)-W i)))
  rw [dist_scale] at tri
  rw [Nat.mul_add] at tri
  omega

theorem open_l1_total {K M e : Nat} (g : Grid K M)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (hM : 1 < M) (f h : Nat → Nat)
    (vf : ∀ k, 0 < k → k < M → f k < K)
    (vh : ∀ k, 0 < k → k < M → h k < K)
    (cf : OpenClose g f e) (ch : OpenClose g h 0) :
    M*l1 (fun i => D*hits (fun k => f (k+1)) i (M-1))
      (fun i => (M-1)*(W (i+1)-W i)) K ≤
    min (2*(M*(D*(M-1)))) (K*(M*(D*(2*e))+2*((M-1)*D))) := by
  have per := sum_mono (n:=K) (fun i hi => Nat.le_of_lt
    (open_token_total g W D ideal hM f h vf vh cf ch hi))
  rw [sum_const, sum_mul] at per
  have cap := l1_cap (fun i => D*hits (fun k => f (k+1)) i (M-1))
    (fun i => (M-1)*(W (i+1)-W i)) K
  rw [sum_mul, sum_mul, hits_total _ (open_valid f vf),
    weights_total W ideal.2.1 ideal.2.2.2.1, ideal.2.2.1] at cap
  have cap' := Nat.mul_le_mul_left M cap
  rw [Nat.mul_add, Nat.mul_comm (M-1) D] at cap'
  exact Nat.le_min.mpr ⟨by omega, per⟩

/-- Relabelling the active support by injective token IDs preserves laws
and same-coin disagreement. InRange on ranks encodes zero-probability protection. -/
theorem relabel_hits (label f : Nat → Nat) (injective : Function.Injective label)
    (i m : Nat) : hits (fun k => label (f k)) (label i) m = hits f i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [hits, ih, injective.eq_iff]

theorem relabel_disagreements (label f h : Nat → Nat)
    (injective : Function.Injective label) (m : Nat) :
    disagreements (fun k => label (f k)) (fun k => label (h k)) m =
      disagreements f h m := by
  unfold disagreements
  congr 1
  funext k
  simp [injective.eq_iff]

/-- Contract transport after deleting zero-weight token IDs.
The two endpoint equalities state that only zero-mass intervals were deleted. -/
theorem compress_close {V K M e : Nat} (original : Grid V M) (active : Grid K M)
    (label ranks f : Nat → Nat)
    (outputs : ∀ k, k < M → f k = label (ranks k))
    (valid : InRange K M ranks)
    (left : ∀ j, j < K → original.cut (label j) = active.cut j)
    (right : ∀ j, j < K → original.cut (label j+1) = active.cut (j+1))
    (good : Close original f e) : Close active ranks e := by
  intro k hk
  have h := good k hk
  rw [outputs k hk, left _ (valid k hk), right _ (valid k hk)] at h
  exact h

#print axioms mismatch_bound
#print axioms coupling
#print axioms token_quantization
#print axioms l1_end_to_end
#print axioms open_token_total
#print axioms open_l1_total

end EndToEnd
