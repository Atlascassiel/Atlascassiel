import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic

/-! # The orbit of a reflection-fixed cubic character

The rotation has order dividing three, and the reflection inverts it.
If no nonzero vector is fixed by both operators, a nonzero character
fixed by the reflection generates exactly two dimensions under rotation.
-/

namespace Syxtek.CohenLenstra

theorem cubic_character_orbit {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (s t : V ≃ₗ[ZMod 3] V) (rotation : ∀ a, s (s (s a)) = a)
    (reflect : ∀ a, t (s a) = s (s (t a)))
    (fixed : ∀ a, s a = a → t a = a → a = 0)
    (v : V) (nonzero : v ≠ 0) (evenChar : t v = v) :
    v + s v + s (s v) = 0 ∧ ∀ c : ZMod 3, s v ≠ c • v := by
  constructor
  · apply fixed
    · simp only [map_add,rotation]
      abel
    · simp only [map_add,reflect,rotation,evenChar]
      abel
  · intro c eigen
    have twice : s (s v) = (c*c) • v := by
      calc
        _ = s (c • v) := congrArg s eigen
        _ = (c*c) • v := by rw [map_smul,eigen,smul_smul]
    have cube (a : ZMod 3) : (a*a)*a=a := by revert a; decide
    have eq : v = c • v := by
      calc
        v = s (s (s v)) := (rotation v).symm
        _ = s ((c*c) • v) := congrArg s twice
        _ = c • v := by rw [map_smul,eigen,smul_smul,cube]
    exact nonzero (fixed v (eigen.trans eq.symm) evenChar)

theorem cubic_orbit_coefficients {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (v w : V) (hv : v ≠ 0) (noEigen : ∀ c : ZMod 3, w ≠ c • v)
    (a b : ZMod 3) (rel : a • v + b • w = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · have ha : a • v = 0 := by simpa [hb] using rel
    exact ⟨(smul_eq_zero.mp ha).resolve_right hv,hb⟩
  · exfalso
    apply noEigen (b⁻¹ * -a)
    have h : b • w = -(a • v) := eq_neg_of_add_eq_zero_right rel
    calc
      w = b⁻¹ • (b • w) := by rw [smul_smul,inv_mul_cancel₀ hb,one_smul]
      _ = (b⁻¹ * -a) • v := by rw [h,← neg_smul,smul_smul]

end Syxtek.CohenLenstra
