import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.NormOneNonics

variable {A B : Type*} [CommGroup A] [CommGroup B]

/-- Norms of two powers with coprime exponents give a norm of the element. -/
theorem descend_norm (N : A →* B) (x y : A) (b : B) (m n u v : ℤ)
    (hx : N x = b ^ m) (hy : N y = b ^ n) (hc : m*u+n*v = 1) :
    N (x^u * y^v) = b := by
  rw [map_mul, map_zpow, map_zpow, hx, hy, ← zpow_mul, ← zpow_mul, ← zpow_add, hc, zpow_one]

/-- Correct a representative by a cube while making its norm exactly one. -/
theorem normalize_cube (N : A →* B) (x y : A) (b : B)
    (hx : N x = b^3) (hy : N y = b) :
    N (x / y^3) = 1 ∧ (x / y^3) * y^3 = x := by
  constructor
  · rw [map_div, map_pow, hx, hy, div_self']
  · exact div_mul_cancel x _

/-- The norm of a cube root is independent of the root when the norm kills 3-torsion. -/
theorem cube_root_norm (N : A →* B) (ht : ∀ t : A, t^3 = 1 → N t = 1)
    (x y : A) (h : x^3 = y^3) : N x = N y := by
  have hq : (x/y)^3 = 1 := by rw [div_pow, h, div_self']
  have hn := ht (x/y) hq
  rwa [map_div, div_eq_one] at hn

/-- Two cubes give the same normalized marking exactly when their roots have equal norms. -/
theorem same_marking_iff (N : A →* B) (ht : ∀ t : A, t^3 = 1 → N t = 1)
    (x y : A) : (∃ r : A, N r = 1 ∧ x^3 = y^3 * r^3) ↔ N x = N y := by
  constructor
  · rintro ⟨r, hr, h⟩
    have hp : x^3 = (y*r)^3 := by rwa [mul_pow]
    simpa [map_mul, hr] using cube_root_norm N ht x (y*r) hp
  · intro h
    refine ⟨x/y, ?_, ?_⟩
    · rw [map_div, h, div_self']
    · rw [← mul_pow, mul_comm y (x/y), div_mul_cancel]

def kernelMarkingSetoid (N : A →* B) (ht : ∀ t : A, t^3 = 1 → N t = 1) :
    Setoid {x : A // (N x)^3 = 1} where
  r x y := ∃ r : A, N r = 1 ∧ x.val^3 = y.val^3 * r^3
  iseqv := {
    refl := fun x => (same_marking_iff N ht x.val x.val).2 rfl
    symm := fun {x y} h => (same_marking_iff N ht y.val x.val).2
      ((same_marking_iff N ht x.val y.val).1 h).symm
    trans := fun {x y z} h k => (same_marking_iff N ht x.val z.val).2
      (((same_marking_iff N ht x.val y.val).1 h).trans ((same_marking_iff N ht y.val z.val).1 k)) }

def markingNorm (N : A →* B) (ht : ∀ t : A, t^3 = 1 → N t = 1) :
    Quotient (kernelMarkingSetoid N ht) → {b : B // b^3 = 1} :=
  Quotient.lift (fun x => ⟨N x.val, x.property⟩)
    (fun x y h => Subtype.ext ((same_marking_iff N ht x.val y.val).1 h))

/-- The kernel classes are in bijection with the base cube roots of unity. -/
theorem markingNorm_bijective (N : A →* B) (ht : ∀ t : A, t^3 = 1 → N t = 1)
    (hs : ∀ b : B, b^3 = 1 → ∃ x : A, N x = b) :
    Function.Bijective (markingNorm N ht) := by
  constructor
  · intro v w
    refine Quotient.inductionOn₂ v w ?_
    intro x y h
    apply Quotient.sound
    apply (same_marking_iff N ht x.val y.val).2
    exact congrArg Subtype.val h
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx⟩ := hs b hb
    refine ⟨Quotient.mk _ ⟨x, by simpa [hx] using hb⟩, ?_⟩
    exact Subtype.ext hx

/-- For the three conjugates, norm one fixes the linear coefficient of the monic cubic. -/
theorem cubic_norm_difference {R : Type*} [CommRing R] (x y z s : R) (hs : s^2 = -3) :
    (x+s)*(y+s)*(z+s) - (x-s)*(y-s)*(z-s) =
      2*s*(x*y+x*z+y*z-3) := by
  linear_combination 2*s*hs

/-- At three the divided cube equation reduces to the separable Artin–Schreier map. -/
theorem cube_at_three {R : Type*} [CommRing R] (s x : R) (hs : s^2 = -3) :
    (1+s*x)^3 = 1+s^3*(x^3-x-s*x^2) := by
  linear_combination (s*x+s^2*x^2)*hs

/-- Intersect a line through the rational point with the norm-one quadric. -/
theorem quadric_line {R : Type*} [CommRing R] (a b c d : R) :
    (1+d*a)*(1+d*b) + (1+d*a)*(1+d*c) + (1+d*b)*(1+d*c) - 3 =
      d*(2*(a+b+c)+d*(a*b+a*c+b*c)) := by ring

/-- Cleared formula for the rational coordinate of a quotient of two torus points. -/
theorem quotient_coordinate {R : Type*} [CommRing R] (x y s : R) (hs : s^2 = -3) :
    (x-y)*s*((y+s)*(x-s)+(y-s)*(x+s)) =
      (x*y+3)*((y+s)*(x-s)-(y-s)*(x+s)) := by
  linear_combination (-2*s*(x-y))*hs

/-- Over the splitting field each numerator of the plane coordinate is a product of two lines. -/
theorem boundary_factor {R : Type*} [CommRing R] (a b c w : R) (hw : w^2-w+1=0) :
    (2*w)*(a*b+b*c+c*a)-2*(a+b+c)*a = (2*w)*(b+w*a)*(c+w*a) := by
  linear_combination (-2*a*(b+c+(w+1)*a))*hw

/-- The cubic order index is the norm of a quadratic expression in the generator. -/
theorem index_product {R : Type*} [CommRing R] (a b c : R) :
    let S := a+b+c
    let P := a*b+b*c+c*a
    (S^2-P-S*a)*(S^2-P-S*b)*(S^2-P-S*c) =
      (a^2+a*b+b^2)*(b^2+b*c+c^2)*(c^2+c*a+a^2) := by
  dsimp
  ring

/-- When two cycle valuations agree, their sum detects equality modulo three. -/
theorem cycle_mod_three : ∀ a b c : ZMod 3, a=b ∨ b=c ∨ c=a →
    (a+b+c=0 ↔ a=b ∧ b=c) := by decide

/-- The two extreme root valuations are determined even when one coefficient cancels. -/
theorem trace_valuation_extrema (u v m n : ℚ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hm : m ≤ u) (hn : n ≤ v)
    (hu : u ≤ 2*v) (hv : v ≤ 2*u) (hmin : m=u ∨ v=2*u)
    (hmax : n=v ∨ u=2*v) : max (2*m) n = 2*u ∧ max (2*n) m = 2*v := by
  constructor
  · apply le_antisymm (max_le (by linarith) (by linarith))
    rcases hmin with h|h
    · calc 2*u = 2*m := by linarith
           _ ≤ max (2*m) n := le_max_left _ _
    · rcases hmax with h'|h'
      · calc 2*u = n := by linarith
             _ ≤ max (2*m) n := le_max_right _ _
      · calc 2*u ≤ 2*m := by linarith
             _ ≤ max (2*m) n := le_max_left _ _
  · apply le_antisymm (max_le (by linarith) (by linarith))
    rcases hmax with h|h
    · calc 2*v = 2*n := by linarith
           _ ≤ max (2*n) m := le_max_left _ _
    · rcases hmin with h'|h'
      · calc 2*v = m := by linarith
             _ ≤ max (2*n) m := le_max_right _ _
      · calc 2*v ≤ 2*n := by linarith
             _ ≤ max (2*n) m := le_max_left _ _

/-- Discriminant of the integral cubic form attached to a primitive Eisenstein trace. -/
theorem integral_trace_discriminant {R : Type*} [CommRing R] (m n h : R) :
    let U := m^2-m*n+n^2
    let V := 2*m^3-3*m^2*n-3*m*n^2+2*n^3
    let b := 2*m-n-6*h
    let d := 3*(2*m-n+2*h)
    b^2*(3*n)^2-4*n*(3*n)^3-4*b^3*d-27*n^2*d^2+18*n*b*(3*n)*d =
      -192*(U^2-4*h*V+18*h^2*U-27*h^4) := by
  dsimp
  ring

end Syxtek.CohenLenstra.NormOneNonics
