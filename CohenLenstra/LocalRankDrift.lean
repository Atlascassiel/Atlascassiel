import CohenLenstra.RankDiscrepancyBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Positive changes in the rank frequencies of two actual field samples -/

namespace Syxtek.CohenLenstra

open Filter
open scoped BigOperators Topology

/-- The BTT local secondary masses for the two splitting possibilities in the
unramified quadratic base agree after stripping their common factor. -/
theorem split_inert_secondary_agree (t : ℝ) :
    (1+t)^3/6 + (1+t^3)/3 = (1+t)*(1+t^2)/2 := by ring

/-- The secondary deficit is larger in the ramified family. The factor
displayed here is relative to the deficit in all fields. -/
theorem ramified_secondary_excess {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    let D := 1+t^2+t^3*(1+t)
    (1+t^3)*(1+t)/D - (1+t^3)*(1+t^2)/D = (1+t^3)*t*(1-t)/D ∧
      0 < (1+t^3)*t*(1-t)/D := by
  dsimp only
  constructor
  · ring
  · exact div_pos (mul_pos (mul_pos (by positivity) h0) (sub_pos.mpr h1)) (by positivity)

/-- A power-saving secondary term forces a signed change when the field sample doubles. -/
theorem doubling_torsion_drift (M : ℕ → ℝ) (b : ℝ)
    (bias : Tendsto (fun n : ℕ => (n : ℝ)^(1/6:ℝ)*(2-M n)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (n : ℝ)^(1/6:ℝ)*(M (2*n)-M n)) atTop
      (𝓝 (b-b/(2:ℝ)^(1/6:ℝ))) := by
  have doubles : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by change n ≤ 2*n; omega) tendsto_id
  have H := bias.sub ((bias.comp doubles).div_const ((2:ℝ)^(1/6:ℝ)))
  apply H.congr' (Eventually.of_forall fun n => ?_)
  change (n : ℝ)^(1/6:ℝ)*(2-M n) - (((2*n:ℕ) : ℝ)^(1/6:ℝ)*(2-M (2*n))) /
    (2:ℝ)^(1/6:ℝ) = (n : ℝ)^(1/6:ℝ)*(M (2*n)-M n)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)]
  have h : (2:ℝ)^(1/6:ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [h]
  ring

/-- An upper estimate for the omitted signed moment leaves a positive change
on at least one individual group in the retained range. -/
theorem atom_gain_of_truncated_moment {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (sub : s ⊆ t) (a old new : ι → ℝ) (d tail : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (upper : (∑ i ∈ t \ s, a i*(new i-old i)) ≤ tail)
    (gain : d*(∑ i ∈ s, a i) + tail < ∑ i ∈ t, a i*(new i-old i)) :
    ∃ i ∈ s, d < new i-old i := by
  apply individual_deficit_witness s a new old d ha
  have split := Finset.sum_sdiff (f := fun i => a i*(new i-old i)) sub
  linarith

end Syxtek.CohenLenstra
