import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.LocalMomentLimits

theorem rank_mixture_means (w a share deficit : ℝ) (hw : w ≠ 2) :
    let high := (2*a-1-share*deficit)/(w-2)
    let one := (1-deficit-w*high)/2
    2*one + w*high = 1-deficit ∧
      (w-2)*high = 2*a-1-share*deficit ∧
      1-one-high = a+(1-share)*deficit/2 := by
  dsimp only
  have h : w-2 ≠ 0 := sub_ne_zero.mpr hw
  constructor
  · ring
  have mass : (w-2)*((2*a-1-share*deficit)/(w-2)) = 2*a-1-share*deficit := by
    field_simp
  exact ⟨mass, by linarith only [mass]⟩

theorem rank_mixture_interior (w a : ℝ) (hw : 2 < w)
    (ha : 1/2 < a) (hroom : 1 < w*(1-a)) :
    let high := (2*a-1)/(w-2)
    0 < high ∧ 0 < (1-w*high)/2 := by
  dsimp only
  have hd : 0 < w-2 := by linarith
  constructor
  · exact div_pos (by linarith) hd
  have small : w*((2*a-1)/(w-2)) < 1 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd).2
    nlinarith
  exact div_pos (sub_pos.mpr small) (by norm_num)

theorem cell_mark_reassignment (n s j : ℕ) (hs : s ≤ n + 3*j)
    (hj : 4*j ≤ s) :
    (n + 3*j - s) + (s - 4*j) + j = n ∧
      2*(s - 4*j) + 8*j = 2*s := by
  omega

theorem sextic_sector_height (a b u : ℝ) (hb : 0 ≤ b)
    (ha : 27*b ≤ a) (hu : u ≤ 14*b) :
    88*a^2 ≤ 729*((a-b-u)^2-4*b*u) := by
  have h₁ : 0 ≤ 9*(a-b-u)-4*a := by linarith
  have h₂ : 0 ≤ 9*(a-b-u)+4*a := by linarith
  have h₃ : 0 ≤ a-27*b := by linarith
  have h₄ : 0 ≤ a+27*b := by linarith
  nlinarith [mul_nonneg h₁ h₂, mul_nonneg h₃ h₄, mul_nonneg hb (sub_nonneg.mpr hu)]

theorem principal_mark_trace (k y a f : ℤ) (hy : y = 1 ∨ y = -1)
    (hcoeff : y*(3*k^2-a) = 1) (hnorm : 3*k^2+f*y^2 = 4*a) :
    f = 3*a-1 ∨ f = 3*a+1 := by
  rcases hy with rfl | rfl
  · left
    linarith only [hcoeff, hnorm]
  · right
    linarith only [hcoeff, hnorm]

theorem principal_mark_factors {R : Type*} [CommRing R] (a : R) :
    4*a^3-3*a-1 = (a-1)*(2*a+1)^2 ∧
    4*a^3-3*a+1 = (a+1)*(2*a-1)^2 := by
  constructor <;> ring

theorem represented_collision (a b c d : ℤ)
    (h : 4*a^3-3*b^2 = 4*c^3-3*d^2) :
    3*(b-d)*(b+d) = 4*(a^3-c^3) := by
  linarith only [h]

theorem represented_unit_param {R : Type*} [CommRing R] (a t : R) :
    4*a^3-3*(a*t)^2 = a^2*(4*a-3*t^2) := by ring

theorem ramified_odd_power {M : Type*} [CommMonoid M] (t j n z : M) (k : ℕ)
    (ht : t^2 = n) (hz : t*j^(2*k+1) = z) :
    (t*j)^(2*k+1) = n^k*z := by
  calc
    (t*j)^(2*k+1) = (t^2)^k * (t*j^(2*k+1)) := by
      rw [mul_pow, pow_add t (2*k) 1, pow_one, pow_mul]
      ac_rfl
    _ = n^k*z := by rw [ht, hz]

theorem ramified_cubic_height (a b y d : ℝ) (ha : 0 < a) (hred : 3*a^2 ≤ d)
    (hnorm : 9*b^2+d*y^2 = 12*a^3) : 3*y^4 ≤ 16*d := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hred) (sq_nonneg y)
  have h₂ : y^2 ≤ 4*a := by
    by_contra! h
    have hp := mul_pos (sq_pos_of_pos ha) (sub_pos.mpr h)
    nlinarith only [hnorm, h₁, sq_nonneg b, hp]
  have h₃ : 0 ≤ 4*a+y^2 := by nlinarith [sq_nonneg y]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) h₃]

end Syxtek.CohenLenstra.LocalMomentLimits
