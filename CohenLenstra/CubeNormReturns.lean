import Mathlib

namespace Syxtek.CohenLenstra.CubeNormReturns

/-- Every nonempty power fibre has the size of the power kernel. -/
theorem power_fiber_card {G : Type*} [CommGroup G] (a : G) (k : ℕ) :
    Nat.card {x : G // x^k = a^k} = Nat.card (powMonoidHom k : G →* G).ker :=
  Nat.card_congr ((powMonoidHom k : G →* G).fiberEquivKer a)

/-- An arbitrary bin of power outputs counts the kernel once for each attainable target. -/
theorem power_bin_card {G : Type*} [CommGroup G] (s : Set G) (k : ℕ) :
    Nat.card {x : G // x^k ∈ s} =
      Nat.card {y : G // y ∈ s ∧ ∃ a : G, a^k = y} * Nat.card (powMonoidHom k : G →* G).ker := by
  let Y := {y : G // y ∈ s ∧ ∃ a : G, a^k = y}
  let e : {x : G // x^k ∈ s} ≃ Σ y : Y, {x : G // x^k = y.1} :=
    { toFun := fun x => ⟨⟨x.1^k, x.2, x.1, rfl⟩, x.1, rfl⟩
      invFun := fun ⟨y,x⟩ => ⟨x.1, x.2.symm ▸ y.2.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
        change x^k = y at hx
        subst y
        rfl }
  let E (y : Y) : {x : G // x^k = y.1} ≃ (powMonoidHom k : G →* G).ker :=
    (Equiv.setCongr (by rw [Classical.choose_spec y.2.2] :
      {x : G | x^k = y.1} = {x : G | x^k = (Classical.choose y.2.2)^k})).trans
      ((powMonoidHom k : G →* G).fiberEquivKer (Classical.choose y.2.2))
  exact (Nat.card_congr (e.trans (Equiv.sigmaEquivProdOfEquiv E))).trans (Nat.card_prod _ _)

/-- The quadratic form of a primitive ideal equals the scaled Euclidean norm. -/
theorem ideal_norm_identity (n B c d m v : ℤ) (hc : 4*n*c = B^2+d) :
    4*n*(n*m^2-B*m*v+c*v^2) = (B*v-2*n*m)^2+d*v^2 := by
  linear_combination v^2*hc

/-- The difference of two scaled approximation errors gives their integral determinant. -/
theorem residual_determinant (n B m v p q : ℤ) :
    q*(B*v-2*n*m)-v*(B*q-2*n*p) = 2*n*(v*p-q*m) := by
  ring

/-- Cancellation of the split and inert secondary rows at a prime of exponent one. -/
theorem secondary_prime_remainder (t : ℝ) :
    (t*(1+t)+t^3*(1+t)^2)-t*((1+t)*(1+t^2)+t^3*(1+t)^2) = -t^5*(1+t) := by
  ring

/-- When the generator is primitive, this invariant fixes the following continued-fraction digit to within two. -/
theorem principal_digit_invariant (d n x v : ℝ) (hn : n ≠ 0) (hx : x ≠ 0) (hv : v ≠ 0) :
    (2*n/(v*|x|))^2 * (d*x^2*v^2/(4*n^2)) = d := by
  simp only [div_pow, mul_pow, sq_abs]
  field_simp
  ring

end Syxtek.CohenLenstra.CubeNormReturns
