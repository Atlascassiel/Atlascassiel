import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.LinearCombination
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

end Syxtek.CohenLenstra.NormOneNonics
