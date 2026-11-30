import Mathlib.Tactic

/-! # Finite bounds for cubic characters evaluated at prescribed split primes -/

namespace Syxtek.CohenLenstra

/-- A prescribed coordinate contributes one net witness exactly when its axis
belongs to the image. The common character-fiber size is at least one. -/
theorem cubic_axis_score (axis : Prop) [Decidable axis] (fiber : ℤ)
    (hf : 1 ≤ fiber) :
    (if axis then fiber else 0) - (fiber - 1) ≤
      (if axis then 1 else 0) := by
  split_ifs <;> omega

/-- With a proper image and a nontrivial kernel, at most half the prescribed
signs are present and each nontrivial kernel has size at least three. -/
theorem cubic_sign_score_nonpos {w fiber : ℝ} (hw : w ≤ 1 / 2)
    (hf : 3 ≤ fiber) : 1 - (1 - w) * fiber ≤ 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hf)]

/-- This is the local difference between the totally split and inert
secondary masses after the common factor is removed. -/
theorem cubic_split_inert_bias (t : ℝ) :
    2 * ((1 + t)^3 / 6) - (1 + t^3) / 3 = t * (1 + t) := by
  ring

/-- The score for a fraction of realized signs never exceeds one. -/
theorem cubic_sign_score_le_one {w fiber : ℝ} (hw : w ≤ 1) (hf : 0 ≤ fiber) :
    1 - (1 - w) * fiber ≤ 1 := by
  have h := mul_nonneg (sub_nonneg.mpr hw) hf
  linarith

end Syxtek.CohenLenstra
