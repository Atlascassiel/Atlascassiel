import Mathlib.Tactic

/-! # Signs in the marked quadratic reflection averages -/

namespace Syxtek.CohenLenstra

/-- Covariance of two independent coordinates in each of two signed product terms. -/
theorem marked_mirror_covariance {R : Type*} [Field R]
    (a b c d z : R) (hz : 1 + z ≠ 0) :
    (a * c + z * b * d) / (1 + z) -
      ((a + z * b) / (1 + z)) * ((c + z * d) / (1 + z)) =
    z * (a - b) * (c - d) / (1 + z) ^ 2 := by
  field_simp
  ring

theorem reflected_inert_secondary_lt_main (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (1+t^3)/(3*((1+t)*(1+t^2)+t^3*(1+t)^2)) < 1/(3*(1+t^3)) := by
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hs : 0 < t + t^2 + 2*t^4 + t^5*(1-t) := by
    have h := sub_pos.mpr ht'
    positivity
  linarith only [show 3*((1+t)*(1+t^2)+t^3*(1+t)^2) -
      (1+t^3)*(3*(1+t^3)) = 3*(t+t^2+2*t^4+t^5*(1-t)) by ring, hs]

theorem mirror_primary_secondary_gt_main (t : ℝ) (hl : 2/3 < t) (hu : t < 1)
    (hc : t^3 = 1/3) :
    11/36 < (t^2*(1+t)^2 +
      t^4*((1+t)*(1+t^2)-(1+t^3)/3))/((1+t)*(1+t^2)+t^3*(1+t)^2) := by
  have ht : 0 < t := by linarith
  have hs : 0 < 75*t^2-11*t-8 := by
    nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < t+2/3 by positivity)]
  have hf : 36*t^2*(1+t)-11*((1+t^2)+t^3*(1+t)) =
      (75*t^2-11*t-8)/3 := by
    linear_combination (25-11*t)*hc
  have hfirst := mul_pos (show 0 < 1+t by positivity)
    (show 0 < 36*t^2*(1+t)-11*((1+t^2)+t^3*(1+t)) by rw [hf]; linarith)
  have hsecond : 0 < t^4*((1+t)*(1+t^2)-(1+t^3)/3) := by
    apply mul_pos (by positivity)
    nlinarith [show 0 < t+t^2+2/3*t^3 by positivity]
  apply (lt_div_iff₀ (by positivity)).2
  linarith only [hfirst, hsecond]

end Syxtek.CohenLenstra
