import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.FirstPrimeTwo

theorem no_cube_or_fifth : ∀ a : ZMod 31,
    a^3 ≠ 3 ∧ a^3 ≠ 28 ∧ a^5 ≠ 3 ∧ a^5 ≠ 28 := by decide

theorem primary_order_of_mixed_mark {G : Type*} [Monoid G] (g : G) (m k : ℕ)
    (hk : 0 < k) (marked : orderOf g = m*k) : orderOf (g^k) = m := by
  have dvd : k ∣ orderOf g := marked ▸ dvd_mul_left k m
  rw [orderOf_pow_of_dvd hk.ne' dvd, marked, Nat.mul_div_cancel _ hk]

theorem lift_cube {R : Type*} [CommRing R] (x y z : R) (k : ℕ)
    (h : x = y + 3^(k+1)*z) : ∃ w : R, x^3 = y^3 + 3^(k+2)*w := by
  refine ⟨y^2*z + 3^(k+1)*y*z^2 + 3*(3^k)^2*z^3, ?_⟩
  rw [h]
  simp only [pow_succ]
  ring

theorem lift_cube_powers {R : Type*} [CommRing R] (x y z : R)
    (h : x = y + 3^2*z) (e : ℕ) :
    ∃ w : R, x^(3^e) = y^(3^e) + 3^(e+2)*w := by
  induction e with
  | zero => exact ⟨z, by simpa using h⟩
  | succ e ih =>
    obtain ⟨w, hw⟩ := ih
    rw [pow_succ (3 : ℕ), pow_mul, pow_mul]
    exact lift_cube _ _ w (e+1) hw

end Syxtek.CohenLenstra.FirstPrimeTwo
