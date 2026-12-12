module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

public section

namespace Syxtek.CohenLenstra.HeckeDirections

variable {S : Type*} [CommRing S]

theorem restriction (a b c v l k y z : S) :
    a*(-l*y-k*z)^3+b*y^3+c*z^3-3*v*(-l*y-k*z)*y*z =
    (b-a*l^3)*y^3+(c-a*k^3)*z^3+3*(v-a*l*k)*(l*y+k*z)*y*z := by
  ring

theorem coefficients {F : Type*} [Field F] (a b c v l k : F)
    (h : (3 : F) ≠ 0) (hl : l ≠ 0) :
    (b-a*l^3 = 0 ∧ c-a*k^3 = 0 ∧ 3*(v-a*l*k)*l = 0) ↔
    (b = a*l^3 ∧ c = a*k^3 ∧ v = a*l*k) := by
  simp [mul_eq_zero, h, hl, sub_eq_zero]

theorem small_minor (r T x y X Y : ℤ) (hr : 2*T^2 < r)
    (hx : |x| ≤ T) (hy : |y| ≤ T) (hX : |X| ≤ T) (hY : |Y| ≤ T)
    (hd : r ∣ x*Y-X*y) : x*Y = X*y := by
  have hs : |x*Y-X*y| < r := by
    calc
      _ ≤ |x*Y|+|X*y| := abs_sub _ _
      _ = |x| * |Y|+|X| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ T*T+T*T := by
        have ht := (abs_nonneg x).trans hx
        gcongr
      _ = 2*T^2 := by ring
      _ < r := hr
  apply sub_eq_zero.mp
  by_contra hn
  have hd' : r ∣ |x*Y-X*y| := by
    rcases le_total 0 (x*Y-X*y) with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, dvd_neg]
  exact (not_le.mpr hs) (Int.le_of_dvd (abs_pos.mpr hn) hd')

theorem recover (v a b c w A B C : ℤ) (hv : 0 < v) (hw : 0 < w)
    (ha : v*A = w*a) (hb : v*B = w*b) (hc : v*C = w*c)
    (hm : |a*b*c-v^3| = |A*B*C-w^3|) (hn : a*b*c-v^3 ≠ 0) :
    v = w ∧ a = A ∧ b = B ∧ c = C := by
  have hi : v^3*(A*B*C-w^3) = w^3*(a*b*c-v^3) := by
    calc
      _ = (v*A)*(v*B)*(v*C)-v^3*w^3 := by ring
      _ = _ := by rw [ha, hb, hc]; ring
  have he := congrArg abs hi
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hv, abs_of_pos hw, ← hm] at he
  have eq := mul_right_cancel₀ (abs_pos.mpr hn).ne' he
  have h : v = w := by
    rcases lt_trichotomy v w with h|h|h
    · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h hv.le (by decide : 3 ≠ 0))) eq)
    · exact h
    · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h hw.le (by decide : 3 ≠ 0))) eq.symm)
  subst w
  exact ⟨rfl, (mul_left_cancel₀ hv.ne' ha).symm, (mul_left_cancel₀ hv.ne' hb).symm,
    (mul_left_cancel₀ hv.ne' hc).symm⟩

theorem ray_minor (x y X Y l : ℤ) (r : ℤ)
    (hx : r ∣ x-y*l) (hX : r ∣ X-Y*l) : r ∣ x*Y-X*y := by
  rw [show x*Y-X*y = (x-y*l)*Y-(X-Y*l)*y by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hX _)

theorem local_counts (p : ℤ) :
    (p-1)*(p^2+p+1) = p^3-1 ∧ p*(p+1) < p^2+p+1 := by
  constructor
  · ring
  · nlinarith

end Syxtek.CohenLenstra.HeckeDirections

#print axioms Syxtek.CohenLenstra.HeckeDirections.restriction
#print axioms Syxtek.CohenLenstra.HeckeDirections.coefficients
#print axioms Syxtek.CohenLenstra.HeckeDirections.small_minor
#print axioms Syxtek.CohenLenstra.HeckeDirections.recover
#print axioms Syxtek.CohenLenstra.HeckeDirections.ray_minor
#print axioms Syxtek.CohenLenstra.HeckeDirections.local_counts
