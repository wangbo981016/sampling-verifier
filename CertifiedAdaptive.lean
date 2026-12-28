import ErrorBudget
import Specialize

/-! Executable adaptive scan with a proved rounding-error invariant.
The abstract rounded subtraction and reduction contracts are explicit inputs.
Replacing them by hardware operations requires separate device proofs. -/
namespace CertifiedAdaptive
open AdaptiveCDF ReusableCDF EndToEnd
set_option autoImplicit false

theorem add_radius {x y cx cy ex ey next rho : Int}
    (hx : Contains (radius cx ex) x) (hy : Contains (radius cy ey) y)
    (hop : Contains (radius (cx+cy) rho) next) :
    Contains (radius next (ex+ey+rho)) (x+y) := by
  rcases hx with ⟨_,_⟩
  rcases hy with ⟨_,_⟩
  rcases hop with ⟨_,_⟩
  constructor <;> dsimp [radius] at * <;> omega

/-- Each internal node carries its computed result and a proved local
absolute rounding bound. Leaves include input/cast error if present. -/
inductive Reduction where
  | leaf (exact center error : Int)
  | join (left right : Reduction) (center rounding : Int)

def Reduction.value : Reduction → Int
  | .leaf x _ _ => x
  | .join a b _ _ => a.value+b.value

def Reduction.center : Reduction → Int
  | .leaf _ c _ => c
  | .join _ _ c _ => c

def Reduction.error : Reduction → Int
  | .leaf _ _ e => e
  | .join a b _ r => a.error+b.error+r

def Reduction.Valid : Reduction → Prop
  | .leaf x c e => Contains (radius c e) x
  | .join a b c r => a.Valid ∧ b.Valid ∧
      Contains (radius (a.center+b.center) r) c

theorem reduction_error (t : Reduction) (valid : t.Valid) :
    Contains (radius t.center t.error) t.value := by
  induction t with
  | leaf x c e => exact valid
  | join a b c r ia ib => exact add_radius (ia valid.1) (ib valid.2.1) valid.2.2

/-- Initial target error includes both total-mass error and multiplication
rounding. All values share one exact integer scale. -/
theorem initial_threshold {total center error target rounding k : Int}
    (hk : 0 ≤ k) (sum : Contains (radius center error) total)
    (mul : Contains (radius (k*center) rounding) target) :
    Contains (radius target (k*error+rounding)) (k*total) := by
  rcases sum with ⟨lo,hi⟩
  have a := Int.mul_le_mul_of_nonneg_left lo hk
  have b := Int.mul_le_mul_of_nonneg_left hi hk
  rcases mul with ⟨_,_⟩
  dsimp [radius] at *
  rw [Int.mul_sub] at a
  rw [Int.mul_add] at b
  constructor <;> dsimp [radius] <;> omega

structure Mass where
  exact : Int
  center : Int
  error : Int

def Certified : List Mass → Prop
  | [] => True
  | a::as => (0 ≤ a.exact ∧ Contains (radius a.center a.error) a.exact) ∧ Certified as

def total : List Mass → Int
  | [] => 0
  | a::as => a.exact+total as

def massPrefix : List Mass → Nat → Int
  | _, 0 => 0
  | [], _+1 => 0
  | a::as, i+1 => a.exact+massPrefix as i

/-- Half-open ownership encodes "first cumulative sum strictly exceeds". -/
def Owns : List Mass → Int → Nat → Prop
  | [], _, _ => False
  | a::_, r, 0 => 0 ≤ r ∧ r < a.exact
  | a::as, r, i+1 => Owns as (r-a.exact) i

def exactPick : List Mass → Int → Nat
  | [], _ => 0
  | a::as, r => if r < a.exact then 0 else 1+exactPick as (r-a.exact)

theorem total_nonnegative {xs : List Mass} (cert : Certified xs) : 0 ≤ total xs := by
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    have := ih cert.2
    have := cert.1.1
    dsimp [total]
    omega

theorem exact_sound {xs : List Mass} (cert : Certified xs) {r : Int}
    (lower : 0 ≤ r) (upper : r < total xs) : Owns xs r (exactPick xs r) := by
  induction xs generalizing r with
  | nil => simp [total] at upper; omega
  | cons a as ih =>
    dsimp [exactPick]
    split
    · exact ⟨lower, by assumption⟩
    · rename_i h
      have next := ih cert.2 (r:=r-a.exact) (by omega)
        (by dsimp [total] at upper; omega)
      simpa only [Nat.add_comm 1, Owns] using next

theorem owns_bounds {xs : List Mass} {r : Int} {i : Nat} (h : Owns xs r i) :
    i < xs.length ∧ massPrefix xs i ≤ r ∧ r < massPrefix xs (i+1) := by
  induction xs generalizing r i with
  | nil => exact False.elim h
  | cons a as ih =>
    cases i with
    | zero => simpa [Owns, massPrefix] using h
    | succ i =>
      have prev := ih h
      simp only [massPrefix, List.length_cons]
      omega

/-- Rounded subtraction is the only arithmetic primitive used by the fast
scan. Its bound is a caller obligation, quantified over reachable operands
here by the stronger convenient universal contract. -/
def SubBound (sub : Int → Int → Int) (rho : Int) : Prop :=
  ∀ a b, Contains (radius (a-b) rho) (sub a b)

def fast (sub : Int → Int → Int) (rho : Int) : List Mass → Int → Int → Option Nat
  | [], _, _ => none
  | a::as, center, error =>
    if 0 ≤ center-error ∧ center+error < a.center-a.error then some 0
    else if a.center+a.error ≤ center-error then
      (fast sub rho as (sub center a.center) (error+a.error+rho)).map Nat.succ
    else none

/-- The fast path never inspects exact weights. A failed certificate restarts
an exact full-row CDF on the original threshold, without drawing again. -/
def sample (sub : Int → Int → Int) (rho : Int)
    (xs : List Mass) (target center error : Int) : Nat :=
  match fast sub rho xs center error with
  | some i => i
  | none => exactPick xs target

/-- Only the finitely many operand pairs along this row's possible scan are
required to obey the bound. No claim about all machine integers or overflow. -/
def SubBoundOn (sub : Int → Int → Int) (rho : Int) : List Mass → Int → Prop
  | [], _ => True
  | a::as, center =>
    Contains (radius (center-a.center) rho) (sub center a.center) ∧
      SubBoundOn sub rho as (sub center a.center)

theorem universal_subbound_on (sub : Int → Int → Int) (rho : Int)
    (h : SubBound sub rho) (xs : List Mass) (center : Int) :
    SubBoundOn sub rho xs center := by
  induction xs generalizing center with
  | nil => trivial
  | cons a as ih => exact ⟨h _ _, ih _⟩

theorem fast_sound_on (sub : Int → Int → Int) (rho : Int)
    {xs : List Mass} (cert : Certified xs) {r center error : Int}
    (rounding : SubBoundOn sub rho xs center)
    (invariant : Contains (radius center error) r) {i : Nat}
    (hit : fast sub rho xs center error = some i) : Owns xs r i := by
  induction xs generalizing r center error i with
  | nil => simp [fast] at hit
  | cons a as ih =>
    dsimp [fast] at hit
    split at hit
    · rename_i safe
      have eq : i = 0 := by simpa using hit.symm
      subst i
      rcases invariant with ⟨_,_⟩
      rcases cert.1.2 with ⟨_,_⟩
      dsimp [radius] at *
      exact ⟨by omega, by omega⟩
    · split at hit
      · have next := update_radius invariant cert.1.2 rounding.1
        cases h : fast sub rho as (sub center a.center) (error+a.error+rho) with
        | none => simp [h] at hit
        | some j =>
          simp only [h, Option.map_some, Option.some.injEq] at hit
          subst i
          exact ih cert.2 rounding.2 next h
      · simp at hit

theorem sample_sound_on (sub : Int → Int → Int) (rho : Int)
    {xs : List Mass} (cert : Certified xs) {r center error : Int}
    (rounding : SubBoundOn sub rho xs center)
    (invariant : Contains (radius center error) r)
    (lower : 0 ≤ r) (upper : r < total xs) :
    Owns xs r (sample sub rho xs r center error) := by
  unfold sample
  cases h : fast sub rho xs center error with
  | none => exact exact_sound cert lower upper
  | some i => exact fast_sound_on sub rho cert rounding invariant h

theorem fast_sound (sub : Int → Int → Int) (rho : Int) (rounding : SubBound sub rho)
    {xs : List Mass} (cert : Certified xs) {r center error : Int}
    (invariant : Contains (radius center error) r) {i : Nat}
    (hit : fast sub rho xs center error = some i) : Owns xs r i := by
  induction xs generalizing r center error i with
  | nil => simp [fast] at hit
  | cons a as ih =>
    dsimp [fast] at hit
    split at hit
    · rename_i safe
      have eq : i = 0 := by simpa using hit.symm
      subst i
      rcases invariant with ⟨_,_⟩
      rcases cert.1.2 with ⟨_,_⟩
      dsimp [radius] at *
      exact ⟨by omega, by omega⟩
    · split at hit
      · have next := update_radius invariant cert.1.2 (rounding center a.center)
        cases h : fast sub rho as (sub center a.center) (error+a.error+rho) with
        | none => simp [h] at hit
        | some j =>
          simp only [h, Option.map_some, Option.some.injEq] at hit
          subst i
          exact ih cert.2 next h
      · simp at hit

theorem sample_sound (sub : Int → Int → Int) (rho : Int) (rounding : SubBound sub rho)
    {xs : List Mass} (cert : Certified xs) {r center error : Int}
    (invariant : Contains (radius center error) r)
    (lower : 0 ≤ r) (upper : r < total xs) :
    Owns xs r (sample sub rho xs r center error) := by
  unfold sample
  cases h : fast sub rho xs center error with
  | none => exact exact_sound cert lower upper
  | some i => exact fast_sound sub rho rounding cert invariant h

/-- Bridge from exact physical ownership to the integer CDF grid. -/
theorem ownership_to_gap {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) {xs : List Mass} (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    {k i : Nat} (owns : Owns xs (k*D : Nat) i) :
    i < K ∧ g.cut i ≤ k ∧ k < g.cut (i+1) := by
  have h := owns_bounds owns
  have hi : i < K := by omega
  rw [scaled i (by omega), scaled (i+1) hi] at h
  have lo : M*W i ≤ k*D := by exact Int.ofNat_le.mp h.2.1
  have up : k*D < M*W (i+1) := by exact Int.ofNat_lt.mp h.2.2
  have b0 := ideal.2.2.2.2 i (by omega)
  have b1 := ideal.2.2.2.2 (i+1) hi
  have lower : g.cut i ≤ k := by
    apply Classical.byContradiction; intro bad
    have := Nat.mul_le_mul_left D (show k+1 ≤ g.cut i by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm D k] at this
    omega
  have upper : k < g.cut (i+1) := by
    apply Classical.byContradiction; intro bad
    have := Nat.mul_le_mul_left D (show g.cut (i+1) ≤ k by omega)
    rw [Nat.mul_comm D k] at this
    omega
  exact ⟨hi, lower, upper⟩

theorem massPrefix_total (xs : List Mass) :
    massPrefix xs xs.length = total xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simpa [massPrefix, total] using congrArg (a.exact+·) ih

def draw (sub : Int → Int → Int) (rho : Int) (xs : List Mass) (D : Nat)
    (center error : Nat → Int) (k : Nat) :=
  sample sub rho xs (k*D : Nat) (center k) (error k)

/-- The complete algorithm-to-gap link. The input representation equality and
rounded arithmetic contracts are explicit. No gap premise is assumed. -/
theorem draw_correct_on {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (sub : Int → Int → Int) (rho : Int) (center error : Nat → Int)
    (rounding : ∀ k, k < M → SubBoundOn sub rho xs (center k))
    (initial : ∀ k, k < M → Contains (radius (center k) (error k)) (k*D : Nat)) :
    InRange K M (draw sub rho xs D center error) ∧
    Close g (draw sub rho xs D center error) 0 := by
  have one (k : Nat) (hk : k < M) :
      draw sub rho xs D center error k < K ∧
      g.cut (draw sub rho xs D center error k) ≤ k ∧
      k < g.cut (draw sub rho xs D center error k+1) := by
    have massTotal : total xs = (M*D : Nat) := by
      rw [← massPrefix_total, length, scaled K (by omega), ideal.2.2.1]
    have ht : (k*D : Nat) < total xs := by
      rw [massTotal]
      exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_right hk ideal.1)
    have owns := sample_sound_on sub rho cert (rounding k hk) (initial k hk)
      (Int.natCast_nonneg _) ht
    exact ownership_to_gap g W D ideal length scaled owns
  exact ⟨fun k hk => (one k hk).1, fun k hk => by
    have := (one k hk).2
    simpa using this⟩

theorem draw_correct {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (sub : Int → Int → Int) (rho : Int) (rounding : SubBound sub rho)
    (center error : Nat → Int)
    (initial : ∀ k, k < M → Contains (radius (center k) (error k)) (k*D : Nat)) :
    InRange K M (draw sub rho xs D center error) ∧
    Close g (draw sub rho xs D center error) 0 := by
  have one (k : Nat) (hk : k < M) :
      draw sub rho xs D center error k < K ∧
      g.cut (draw sub rho xs D center error k) ≤ k ∧
      k < g.cut (draw sub rho xs D center error k+1) := by
    have massTotal : total xs = (M*D : Nat) := by
      rw [← massPrefix_total, length, scaled K (by omega), ideal.2.2.1]
    have ht : (k*D : Nat) < total xs := by
      rw [massTotal]
      exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_right hk ideal.1)
    have owns := sample_sound sub rho rounding cert (initial k hk)
      (Int.natCast_nonneg _) ht
    exact ownership_to_gap g W D ideal length scaled owns
  exact ⟨fun k hk => (one k hk).1, fun k hk => by
    have := (one k hk).2
    simpa using this⟩

/-- A reduction tree plus multiplication contracts supplies draw_correct's
initial invariant. Error grows with k in this exact integer representation. -/
theorem reduction_draw_correct_on {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (tree : Reduction) (treeValid : tree.Valid) (treeValue : tree.value = (D : Int))
    (sub : Int → Int → Int) (rho : Int) (center mulError : Nat → Int)
    (rounding : ∀ k, k < M → SubBoundOn sub rho xs (center k))
    (multiplication : ∀ k, k < M →
      Contains (radius ((k : Int)*tree.center) (mulError k)) (center k)) :
    InRange K M (draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k)) ∧
    Close g (draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k)) 0 := by
  apply draw_correct_on g W D ideal xs cert length scaled sub rho _ _ rounding
  intro k hk
  have init := initial_threshold (Int.natCast_nonneg k)
    (reduction_error tree treeValid) (multiplication k hk)
  rw [treeValue] at init
  simpa using init

theorem reduction_draw_correct {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (tree : Reduction) (treeValid : tree.Valid) (treeValue : tree.value = (D : Int))
    (sub : Int → Int → Int) (rho : Int) (rounding : SubBound sub rho)
    (center mulError : Nat → Int)
    (multiplication : ∀ k, k < M →
      Contains (radius ((k : Int)*tree.center) (mulError k)) (center k)) :
    InRange K M (draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k)) ∧
    Close g (draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k)) 0 := by
  apply draw_correct g W D ideal xs cert length scaled sub rho rounding
  intro k hk
  have init := initial_threshold (Int.natCast_nonneg k)
    (reduction_error tree treeValid) (multiplication k hk)
  rw [treeValue] at init
  simpa using init

/-- Concrete end-to-end theorem for the algorithm, including arbitrary
(non-monotone) rounded subtraction satisfying its stated error contract. -/
theorem draw_end_to_end_on {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (sub : Int → Int → Int) (rho : Int) (center error : Nat → Int)
    (rounding : ∀ k, k < M → SubBoundOn sub rho xs (center k))
    (initial : ∀ k, k < M → Contains (radius (center k) (error k)) (k*D : Nat))
    (reference : Nat → Nat) (vr : InRange K M reference) (cr : Close g reference 0) :
    let f := draw sub rho xs D center error
    disagreements f reference M = 0 ∧
    l1 (fun i => M*(W (i+1)-W i)) (fun i => D*hits f i M) K ≤
      min (2*(D*M)) (K*D) := by
  dsimp only
  have good := draw_correct_on g W D ideal xs cert length scaled sub rho center error rounding initial
  have mis := mismatch_bound g _ reference good.1 vr good.2 cr
  have tv := l1_rng g W D ideal _ good.1 good.2
  exact ⟨by simpa using mis, tv⟩

theorem draw_end_to_end {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (sub : Int → Int → Int) (rho : Int) (rounding : SubBound sub rho)
    (center error : Nat → Int)
    (initial : ∀ k, k < M → Contains (radius (center k) (error k)) (k*D : Nat))
    (reference : Nat → Nat) (vr : InRange K M reference) (cr : Close g reference 0) :
    let f := draw sub rho xs D center error
    disagreements f reference M = 0 ∧
    l1 (fun i => M*(W (i+1)-W i)) (fun i => D*hits f i M) K ≤
      min (2*(D*M)) (K*D) := by
  dsimp only
  have good := draw_correct g W D ideal xs cert length scaled sub rho rounding center error initial
  have mis := mismatch_bound g _ reference good.1 vr good.2 cr
  have tv := l1_rng g W D ideal _ good.1 good.2
  exact ⟨by simpa using mis, tv⟩

/-- Open-grid specialization for the same certified algorithm. -/
theorem draw_open_end_to_end {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (hM : 1 < M) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (sub : Int → Int → Int) (rho : Int) (rounding : SubBound sub rho)
    (center error : Nat → Int)
    (initial : ∀ k, k < M → Contains (radius (center k) (error k)) (k*D : Nat)) :
    let f := draw sub rho xs D center error
    M*l1 (fun i => D*hits (fun k => f (k+1)) i (M-1))
      (fun i => (M-1)*(W (i+1)-W i)) K ≤
      min (2*(M*(D*(M-1)))) (K*(2*((M-1)*D))) := by
  dsimp only
  have good := draw_correct g W D ideal xs cert length scaled sub rho rounding center error initial
  have v : ∀ k, 0 < k → k < M → draw sub rho xs D center error k < K :=
    fun k _ hk => good.1 k hk
  have c : OpenClose g (draw sub rho xs D center error) 0 :=
    fun k _ hk => good.2 k hk
  simpa using open_l1_total g W D ideal hM _ _ v v c c

def exactCDF {K M : Nat} (g : Grid K M) (k : Nat) :=
  Once.first g.cut k K

theorem exactCDF_correct {K M : Nat} (g : Grid K M) :
    InRange K M (exactCDF g) ∧ Close g (exactCDF g) 0 := by
  have one (k : Nat) (hk : k < M) :
      exactCDF g k < K ∧ g.cut (exactCDF g k) ≤ k ∧ k < g.cut (exactCDF g k+1) := by
    apply Once.first_bounds g.cut g.zero k K
    rwa [g.total]
  exact ⟨fun k hk => (one k hk).1, fun k hk => by simpa using (one k hk).2⟩

/-- One theorem for the entire reduction-to-distribution chain. Neither the
initial invariant nor the gap is a premise. Device operation bounds remain
explicit, finite-row proof obligations. -/
theorem reduction_end_to_end {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (tree : Reduction) (treeValid : tree.Valid) (treeValue : tree.value = (D : Int))
    (sub : Int → Int → Int) (rho : Int) (center mulError : Nat → Int)
    (rounding : ∀ k, k < M → SubBoundOn sub rho xs (center k))
    (multiplication : ∀ k, k < M →
      Contains (radius ((k : Int)*tree.center) (mulError k)) (center k)) :
    let f := draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k)
    disagreements f (exactCDF g) M = 0 ∧
    l1 (fun i => M*(W (i+1)-W i)) (fun i => D*hits f i M) K ≤
      min (2*(D*M)) (K*D) := by
  dsimp only
  have good := reduction_draw_correct_on g W D ideal xs cert length scaled
    tree treeValid treeValue sub rho center mulError rounding multiplication
  have ref := exactCDF_correct g
  have mis := mismatch_bound g _ _ good.1 ref.1 good.2 ref.2
  exact ⟨by simpa using mis, l1_rng g W D ideal _ good.1 good.2⟩

/-- The same chain restricted to the open grid, retaining its endpoint term. -/
theorem reduction_open_end_to_end {K M : Nat} (g : Grid K M) (W : Nat → Nat) (D : Nat)
    (ideal : Limits.Ideal g W D) (hM : 1 < M) (xs : List Mass) (cert : Certified xs)
    (length : xs.length = K)
    (scaled : ∀ i, i ≤ K → massPrefix xs i = (M*W i : Nat))
    (tree : Reduction) (treeValid : tree.Valid) (treeValue : tree.value = (D : Int))
    (sub : Int → Int → Int) (rho : Int) (center mulError : Nat → Int)
    (rounding : ∀ k, k < M → SubBoundOn sub rho xs (center k))
    (multiplication : ∀ k, k < M →
      Contains (radius ((k : Int)*tree.center) (mulError k)) (center k)) :
    let f := draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k)
    M*l1 (fun i => D*hits (fun k => f (k+1)) i (M-1))
      (fun i => (M-1)*(W (i+1)-W i)) K ≤
      min (2*(M*(D*(M-1)))) (K*(2*((M-1)*D))) := by
  dsimp only
  have good := reduction_draw_correct_on g W D ideal xs cert length scaled
    tree treeValid treeValue sub rho center mulError rounding multiplication
  have v : ∀ k, 0 < k → k < M →
      draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k) k < K :=
    fun k _ hk => good.1 k hk
  have c : OpenClose g
      (draw sub rho xs D center (fun k => (k : Int)*tree.error+mulError k)) 0 :=
    fun k _ hk => good.2 k hk
  simpa using open_l1_total g W D ideal hM _ _ v v c c

#print axioms reduction_end_to_end
#print axioms reduction_open_end_to_end
#print axioms reduction_error
#print axioms sample_sound_on
#print axioms draw_end_to_end_on
#print axioms sample_sound
#print axioms reduction_draw_correct
#print axioms draw_end_to_end
end CertifiedAdaptive
