import Limits

/-! Conditional proof obligations for adaptive inverse CDF.
No claim about a particular device reduction tree is made. All numbers below
are scaled integer enclosures; the caller must round bounds outward. -/
namespace AdaptiveCDF
set_option autoImplicit false

structure Enclosure where
  lo : Int
  hi : Int

def Contains (a : Enclosure) (x : Int) : Prop := a.lo ≤ x ∧ x ≤ a.hi

def radius (center error : Int) : Enclosure :=
  ⟨center - error, center + error⟩

def subtract (a b : Enclosure) : Enclosure :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

theorem subtract_sound {a b : Enclosure} {x y : Int}
    (hx : Contains a x) (hy : Contains b y) :
    Contains (subtract a b) (x-y) := by
  rcases hx with ⟨hx0,hx1⟩
  rcases hy with ⟨hy0,hy1⟩
  constructor <;> dsimp [subtract] <;> omega

/-- Including arithmetic rounding in every update preserves the radius.
This applies to a high+low residual as well as a scalar residual, once its
local rounding error has been proved. -/
theorem update_radius {r s rh sh next er es rho : Int}
    (hr : Contains (radius rh er) r)
    (hs : Contains (radius sh es) s)
    (hop : Contains (radius (rh-sh) rho) next) :
    Contains (radius next (er+es+rho)) (r-s) := by
  rcases hr with ⟨hr0,hr1⟩
  rcases hs with ⟨hs0,hs1⟩
  rcases hop with ⟨ho0,ho1⟩
  constructor <;> dsimp [radius] at * <;> omega

theorem forward_hit {a : Enclosure} {r p : Int}
    (h : Contains a r) (lo : 0 ≤ a.lo) (hi : a.hi < p) :
    0 ≤ r ∧ r < p := by
  rcases h with ⟨h0,h1⟩
  constructor <;> omega

theorem reverse_hit {a : Enclosure} {r p : Int}
    (h : Contains a r) (lo : 0 < a.lo) (hi : a.hi ≤ p) :
    0 < r ∧ r ≤ p := by
  rcases h with ⟨h0,h1⟩
  constructor <;> omega

theorem forward_skip {a b : Enclosure} {r p : Int}
    (hr : Contains a r) (hp : Contains b p) (safe : b.hi ≤ a.lo) :
    p ≤ r := by
  rcases hr with ⟨hr0,hr1⟩
  rcases hp with ⟨hp0,hp1⟩
  omega

theorem reverse_skip {a b : Enclosure} {r p : Int}
    (hr : Contains a r) (hp : Contains b p) (safe : b.hi < a.lo) :
    p < r := by
  rcases hr with ⟨hr0,hr1⟩
  rcases hp with ⟨hp0,hp1⟩
  omega

theorem cell_owned {cellLo cellHi left right x : Int}
    (inside : cellLo ≤ x ∧ x < cellHi)
    (lower : left ≤ cellLo) (upper : cellHi ≤ right) :
    left ≤ x ∧ x < right := by
  rcases inside with ⟨h0,h1⟩
  constructor <;> omega

/-- Turn Limits.one_token's absolute bound into a requested relative bound.
num/den is the relative budget. Requires the minimum weight inequality. -/
theorem relative_token {V M : Nat} (g : ReusableCDF.Grid V M)
    (W : Nat → Nat) (D : Nat) (ideal : Limits.Ideal g W D)
    (f : Nat → Nat) (e : Nat)
    (valid : ReusableCDF.InRange V M f)
    (good : ReusableCDF.Close g f e) {i : Nat} (hi : i < V)
    (num den : Nat)
    (budget : den * (D * (2*e+1)) ≤ num * (M*(W (i+1)-W i))) :
    den * (M*(W (i+1)-W i)) ≤ den * (D*ReusableCDF.hits f i M) +
      num * (M*(W (i+1)-W i)) ∧
    den * (D*ReusableCDF.hits f i M) ≤ den * (M*(W (i+1)-W i)) +
      num * (M*(W (i+1)-W i)) := by
  obtain ⟨hl,hu⟩ := Limits.one_token g W D ideal f e valid good hi
  have l := Nat.mul_le_mul_left den hl
  have u := Nat.mul_le_mul_left den hu
  rw [Nat.mul_add] at l u
  exact ⟨Nat.le_trans l (Nat.add_le_add_left budget _),
    Nat.le_trans u (Nat.add_le_add_left budget _)⟩

#print axioms update_radius
#print axioms relative_token
end AdaptiveCDF
