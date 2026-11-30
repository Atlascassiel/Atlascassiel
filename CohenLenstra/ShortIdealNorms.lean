import Mathlib.Tactic

/-! # Separation and search bounds for primitive quadratic-form values

The positive integer `4*a*c-b^2` is the absolute discriminant.
The lemmas apply to the integral forms used to find roots of ideal classes.
-/

namespace Syxtek.CohenLenstra

def formNorm (a b c u v : ℤ) : ℤ := a*u^2+b*u*v+c*v^2

theorem form_norm_identity (a b c u v : ℤ) :
    4*a*formNorm a b c u v =
      (2*a*u+b*v)^2 + (4*a*c-b^2)*v^2 := by
  unfold formNorm
  ring

theorem form_norm_coordinate_bounds {a b c u v B : ℤ}
    (ha : 0 ≤ a) (hdisc : 0 ≤ 4*a*c-b^2) (hB : formNorm a b c u v ≤ B) :
    (4*a*c-b^2)*v^2 ≤ 4*a*B ∧ (2*a*u+b*v)^2 ≤ 4*a*B := by
  have upper := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4*a by positivity)
  rw [form_norm_identity] at upper
  have hs := sq_nonneg (2*a*u+b*v)
  have hv := mul_nonneg hdisc (sq_nonneg v)
  omega

theorem primitive_form_norm_below_gap {a b c u v : ℤ}
    (hdisc : 0 ≤ 4*a*c-b^2) (primitive : IsCoprime u v)
    (small : 4*a*formNorm a b c u v < 4*a*c-b^2) :
    v = 0 ∧ formNorm a b c u v = a := by
  have zero : v = 0 := by
    by_contra hn
    have hn2 : v^2 ≠ 0 := pow_ne_zero 2 hn
    have hv2 : 1 ≤ v^2 := by have := sq_nonneg v; omega
    have low := mul_le_mul_of_nonneg_left hv2 hdisc
    rw [mul_one] at low
    rw [form_norm_identity] at small
    have := sq_nonneg (2*a*u+b*v)
    omega
  subst v
  obtain ⟨k,l,h⟩ := primitive
  have hprod : k*u = 1 := by simpa using h
  have hu : IsUnit u := isUnit_of_dvd_one ⟨k, by simpa [mul_comm] using hprod.symm⟩
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp [formNorm]

/-- If the primitive power of order `j+1+z` has norm at least `d`, this
bounds the norm of the intermediate primitive power of order `j+1`. -/
theorem primitive_power_norm_envelope (ell s d j z : ℕ)
    (principal : d ≤ ell*s^(j+1+z)) :
    d^j * (ell*s)^z ≤ (ell*s^(j+1))^(j+z) := by
  have exponents : (j+1+z)*j+z = (j+1)*(j+z) := by ring
  calc
    _ ≤ (ell*s^(j+1+z))^j * (ell*s)^z :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left principal _)
    _ = (ell^j*ell^z) * (s^((j+1+z)*j)*s^z) := by
      simp only [mul_pow, pow_mul]
      ac_rfl
    _ = _ := by rw [← pow_add, ← pow_add, exponents, pow_mul, mul_pow]

/-- A primitive generator in an integral quadratic basis has norm coprime
to the coefficient of the second basis element, including at two. -/
theorem primitive_norm_coprime_coordinate (t c x v : ℤ) (primitive : IsCoprime x v) :
    IsCoprime (formNorm 1 t c x v) v := by
  obtain ⟨a,b,h⟩ := primitive
  refine ⟨a^2, 2*a*b*x+b^2*v-a^2*(t*x+c*v), ?_⟩
  calc
    _ = (a*x+b*v)^2 := by unfold formNorm; ring
    _ = 1 := by rw [h]; norm_num

end Syxtek.CohenLenstra
