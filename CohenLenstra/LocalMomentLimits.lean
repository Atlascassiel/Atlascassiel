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

end Syxtek.CohenLenstra.LocalMomentLimits
