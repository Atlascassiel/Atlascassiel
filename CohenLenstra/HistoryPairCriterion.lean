import Mathlib.Tactic

/-! # Recovering a conditional transition from marginal and paired field counts -/

namespace Syxtek.CohenLenstra

open Filter
open scoped Topology

/-- E counts an extended history, F its prefix, M the broader current-rank
event, and Q the corresponding two-rank event. The estimate remains valid
when the current rank is rare or absent. -/
theorem pair_count_square_bound (E F M Q k : ℝ) (hE : 0 ≤ E) (hF : E ≤ F)
    (hM : F ≤ M) (one : F ≤ 1) :
    (E-k*F)^2 ≤ (1+|k|) * (|E*M-F*Q| + |Q-k*M|) := by
  have f0 := hE.trans hF
  have m0 := f0.trans hM
  have c0 : 0 ≤ 1+|k| := by positivity
  have bounded : |E-k*F| ≤ (1+|k|)*M := by
    calc
      |E-k*F| ≤ |E|+|k*F| := abs_sub _ _
      _ = E + |k| * F := by rw [abs_mul,abs_of_nonneg hE,abs_of_nonneg f0]
      _ ≤ M + |k| * M := add_le_add (hF.trans hM) (mul_le_mul_of_nonneg_left hM (abs_nonneg _))
      _ = _ := by ring
  have cross : |M*(E-k*F)| ≤ |E*M-F*Q| + |Q-k*M| := by
    rw [show M*(E-k*F) = (E*M-F*Q) + F*(Q-k*M) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg f0]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) one) _
  calc
    (E-k*F)^2 = |E-k*F| * |E-k*F| := by rw [←pow_two,sq_abs]
    _ ≤ ((1+|k|)*M)*|E-k*F| := mul_le_mul_of_nonneg_right bounded (abs_nonneg _)
    _ = (1+|k|)*|M*(E-k*F)| := by rw [abs_mul,abs_of_nonneg m0,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left cross c0

/-- Conditional independence of the past, together with the calibration of
the current and next ranks, implies the whole fixed-history transition. -/
theorem conditional_transition_of_pair_counts (E F M Q : ℕ → ℝ) (k : ℝ)
    (hE : ∀ X, 0 ≤ E X) (hF : ∀ X, E X ≤ F X) (hM : ∀ X, F X ≤ M X)
    (one : ∀ X, F X ≤ 1)
    (memory : Tendsto (fun X => E X*M X-F X*Q X) atTop (𝓝 0))
    (marginal : Tendsto (fun X => Q X-k*M X) atTop (𝓝 0)) :
    Tendsto (fun X => E X-k*F X) atTop (𝓝 0) := by
  have limit : Tendsto (fun X => (1+|k|) * (|E X*M X-F X*Q X| + |Q X-k*M X|))
      atTop (𝓝 0) := by
    simpa using (memory.abs.add marginal.abs).const_mul (1+|k|)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp limit (ε^2) (sq_pos_of_pos he)
  refine ⟨N,fun X hX => ?_⟩
  have h := hN X hX
  have b := pair_count_square_bound (E X) (F X) (M X) (Q X) k (hE X) (hF X) (hM X) (one X)
  rw [Real.dist_eq,sub_zero,abs_lt] at h
  rw [Real.dist_eq,sub_zero]
  nlinarith [sq_abs (E X-k*F X),abs_nonneg (E X-k*F X),h.2]

private theorem four_cell_bound (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) : 4*|x*w-y*z| ≤ (x+y+z+w)^2 := by
  have a : (x+w)^2 ≤ (x+y+z+w)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have b : (y+z)^2 ≤ (x+y+z+w)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  rcases le_total 0 (x*w-y*z) with positive | negative
  · rw [abs_of_nonneg positive]
    nlinarith [sq_nonneg (x-w),mul_nonneg hy hz]
  · rw [abs_of_nonpos negative]
    nlinarith [sq_nonneg (y-z),mul_nonneg hx hw]

/-- Sharp square-root bound for the difference after pooling earlier histories. -/
theorem conditional_error_half_sqrt (E F M Q k : ℝ)
    (hE : 0 ≤ E) (hF : E ≤ F) (hQ : E ≤ Q) (total : F+Q-E ≤ M) :
    |E-k*F| ≤ Real.sqrt |E*M-F*Q| / 2 + |Q-k*M| := by
  have f0 := hE.trans hF
  have fm : F ≤ M := by linarith
  have m0 := f0.trans fm
  by_cases zero : M = 0
  · have ff : F = 0 := by linarith
    have ee : E = 0 := by linarith
    simp [zero,ff,ee]
  have mp := lt_of_le_of_ne m0 (Ne.symm zero)
  let D := E*M-F*Q
  have cells := four_cell_bound E (F-E) (Q-E) (M-F-Q+E) hE
    (sub_nonneg.mpr hF) (sub_nonneg.mpr hQ) (by linarith)
  rw [show E*(M-F-Q+E)-(F-E)*(Q-E) = D by dsimp [D]; ring,
      show E+(F-E)+(Q-E)+(M-F-Q+E)=M by ring] at cells
  have root := Real.sqrt_nonneg |D|
  have square := Real.sq_sqrt (abs_nonneg D)
  have twice : 2*Real.sqrt |D| ≤ M := by nlinarith
  have scaled : |D| ≤ M*(Real.sqrt |D| / 2) := by
    nlinarith [mul_nonneg root (sub_nonneg.mpr twice)]
  apply le_of_mul_le_mul_left (a := M) _ mp
  calc
    M*|E-k*F| = |D+F*(Q-k*M)| := by
      rw [show D+F*(Q-k*M) = M*(E-k*F) by dsimp [D]; ring,abs_mul,abs_of_nonneg m0]
    _ ≤ |D| + F * |Q-k*M| := by simpa [abs_mul,abs_of_nonneg f0] using abs_add_le D (F*(Q-k*M))
    _ ≤ M*(Real.sqrt |D| / 2) + M * |Q-k*M| :=
      add_le_add scaled (mul_le_mul_of_nonneg_right fm (abs_nonneg _))
    _ = _ := by dsimp only [D]; ring

end Syxtek.CohenLenstra
