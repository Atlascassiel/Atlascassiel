import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.QuinticDirectFactor

/-- A nonzero reading on a class rules out a fifth root of that class. -/
theorem no_fifth_root {A : Type*} [AddCommGroup A] (χ : A →+ ZMod 5) (a : A)
    (h : χ a ≠ 0) : ¬ ∃ b : A, 5 • b = a := by
  rintro ⟨b, rfl⟩
  exact h (by simpa only [map_nsmul] using (show ∀ z : ZMod 5, 5 • z = 0 by decide) (χ b))

/-- Reduction modulo five kills each element of order dividing five in Z/25. -/
theorem order_five_reduces_zero :
    ∀ z : ZMod 25, 5 • z = 0 → (z.val : ZMod 5) = 0 := by
  decide

/-- The signed norm of the function with divisor five times the marked point. -/
theorem function_norm {R : Type*} [CommRing R] (x : R) :
    (4*x^2-30*x+55)^2 + (x-4)*(4*x^2-30*x+55) -
      (x-4)^2*(x^3-x^2-10*x-20) = -(x-5)^5 := by
  ring

/-- Clearing the denominator of the isogeny gives its monic cusp fiber. -/
theorem fiber_at_five {R : Type*} [CommRing R] (z : R) :
    (z^5-2*z^4+3*z^3-2*z+1)-5*z^2*(z-1)^2 =
      z^5-7*z^4+13*z^3-5*z^2-2*z+1 := by
  ring

/-- A nonzero reading on an order-five class also obstructs a character lift. -/
theorem no_character_lift {A : Type*} [AddCommGroup A] (χ : A →+ ZMod 5) (a : A)
    (ha : 5 • a = 0) (h : χ a ≠ 0) :
    ¬ ∃ ψ : A →+ ZMod 25, ∀ x, χ x = ((ψ x).val : ZMod 5) := by
  rintro ⟨ψ, hψ⟩
  exact h ((hψ a).trans (order_five_reduces_zero _ (by rw [← map_nsmul, ha, map_zero])))

/-- Rescale a marked map to produce a section when its reading is nonzero. -/
theorem normalized_section {A : Type*} [AddCommGroup A] (i : ZMod 5 →+ A)
    (χ : A →+ ZMod 5) (u : ZMod 5) (hu : u ≠ 0)
    (h : ∀ z, χ (i z) = u * z) (z : ZMod 5) : χ (i (u⁻¹ * z)) = z := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [h, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

end Syxtek.CohenLenstra.QuinticDirectFactor
