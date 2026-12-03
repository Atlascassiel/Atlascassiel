import FourierBoundaryTail

/-!
# The logarithmic boundary value of the exponential zeta function

We compare its absolutely convergent Dirichlet series for real s > 1
and the Taylor series of the logarithm on a radius r < 1. Their
first N terms have the same limit. Both limiting errors are at most
2 / ((N+1) |1-z|) for a unit phase z distinct from one.
-/

namespace CohenLenstraWork.ExponentialZetaBoundary

open Complex HurwitzZeta Filter Finset Topology Real
open CohenLenstraWork.FourierBoundaryTail

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2*π*x : ℝ)*I)

theorem phase_norm (x : ℝ) : ‖phase x‖=1 := norm_exp_ofReal_mul_I _

theorem phase_real_gap (x : ℝ) (hx : 0<x) (hx' : x<1) : 0 < (1-phase x).re := by
  have s := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx)
    (show π*x < π by nlinarith only [mul_lt_mul_of_pos_left hx' Real.pi_pos])
  rw [phase,sub_re,one_re,show 2*π*x = 2*(π*x) by ring,exp_mul_I]
  simp only [add_re,mul_I_re,Complex.cos_ofReal_re,Complex.sin_ofReal_im,neg_zero,add_zero,
    Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (π*x),sq_pos_of_pos s]

private theorem dirichlet_series (x s : ℝ) (hs : 1<s) :
    HasSum (fun n : ℕ ↦ phase x^(n+1) * ((((n : ℝ)+1)^(-s) : ℝ) : ℂ)) (expZeta x s) := by
  let f (n : ℕ) := Complex.exp (2*(π : ℂ)*I*x*n) / (n : ℂ)^(s : ℂ)
  have orig : HasSum f (expZeta x s) := hasSum_expZeta_of_one_lt_re x (by simpa using hs)
  have f0 : f 0=0 := by simp [f,Complex.zero_cpow (show (s : ℂ) ≠ 0 by exact_mod_cast (show s ≠ 0 by linarith))]
  have shifted : HasSum (fun n : ℕ ↦ f (n+1)) (expZeta x s) := by
    simpa only [sum_range_one,f0,sub_zero] using (hasSum_nat_add_iff' 1).mpr orig
  apply shifted.congr_fun
  intro n
  rw [phase,← Complex.exp_nat_mul,Complex.ofReal_cpow (by positivity),ofReal_neg,Complex.cpow_neg]
  dsimp [f]
  push_cast
  congr 1
  · congr 1
    ring

private theorem dirichlet_estimate (x : ℝ) (hx : 0<x) (hx' : x<1) (N : ℕ) :
    ‖(1-phase x)*(expZeta x 1 -
      ∑ n ∈ range N, phase x^(n+1) * ((1/((n : ℝ)+1) : ℝ) : ℂ))‖ ≤ 2*(1/((N : ℝ)+1)) := by
  have ha : (x : UnitAddCircle) ≠ 0 :=
    fun h ↦ hx.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hx.le,hx'⟩).mp h)
  apply boundary_estimate (l := 𝓝[>] (1 : ℝ)) _ (phase_norm x)
    (fun s n ↦ ((n : ℝ)+1)^(-s)) _ (fun s : ℝ ↦ expZeta x s)
  · intro n
    have c : Continuous (fun s : ℝ ↦ ((n : ℝ)+1)^(-s)) :=
      (Real.continuous_const_rpow (by positivity)).comp continuous_neg
    simpa [ContinuousWithinAt,Real.rpow_neg_one,one_div] using c.continuousAt.continuousWithinAt (s := Set.Ioi 1) (x := 1)
  · have g : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
      continuous_ofReal.continuousAt.continuousWithinAt
    simpa only [Function.comp_def,ofReal_one] using
      ((differentiable_expZeta_of_ne_zero ha ((1 : ℝ) : ℂ)).continuousAt.tendsto.comp g)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 1<s at hs
    refine ⟨fun i j hij ↦ Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      (by linarith),fun n ↦ Real.rpow_nonneg (by positivity) _,dirichlet_series x s hs⟩

private theorem radial_estimate (z : ℂ) (hz : ‖z‖=1) (cut : 0 < (1-z).re) (N : ℕ) :
    ‖(1-z)*(-Complex.log (1-z) -
      ∑ n ∈ range N, z^(n+1) * ((1/((n : ℝ)+1) : ℝ) : ℂ))‖ ≤ 2*(1/((N : ℝ)+1)) := by
  apply boundary_estimate (l := 𝓝[<] (1 : ℝ)) _ hz
    (fun r n ↦ r^(n+1)/((n : ℝ)+1)) _ (fun r : ℝ ↦ -Complex.log (1-z*r))
  · intro n
    have c : Continuous (fun r : ℝ ↦ r^(n+1)/((n : ℝ)+1)) := by fun_prop
    simpa only [ContinuousWithinAt,one_pow] using c.continuousAt.continuousWithinAt (s := Set.Iio 1) (x := 1)
  · have g : Continuous (fun r : ℝ ↦ 1-z*r) := by fun_prop
    have J : 1-z*(1 : ℝ) ∈ slitPlane := by simpa using mem_slitPlane_iff.mpr (Or.inl cut)
    have g' : Tendsto (fun r : ℝ ↦ 1-z*r) (𝓝[<] (1 : ℝ)) (𝓝 (1-z*(1 : ℝ))) :=
      g.continuousAt.continuousWithinAt
    simpa only [Function.comp_def,ofReal_one,mul_one] using ((continuousAt_clog J).tendsto.comp g').neg
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with r hr hr0
    change r<1 at hr
    change 0<r at hr0
    refine ⟨?_,fun n ↦ by positivity,?_⟩
    · intro i j hij
      apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hr0.le hr.le (by omega)) (by positivity)
      exact_mod_cast Nat.add_le_add_right hij 1
    · have good : ‖z*(r : ℂ)‖ < 1 := by simpa [hz,Real.norm_eq_abs,abs_of_pos hr0] using hr
      apply (Complex.hasSum_taylorSeries_neg_log' good).congr_fun
      intro n
      push_cast
      rw [mul_pow]
      ring

theorem expZeta_one (x : ℝ) (hx : 0<x) (hx' : x<1) :
    expZeta x 1 = -Complex.log (1-phase x) := by
  let z := phase x
  let L := expZeta x 1
  let M := -Complex.log (1-z)
  have cut := phase_real_gap x hx hx'
  have estimate (N : ℕ) : ‖(1-z)*(L-M)‖ ≤ 4*(1/((N : ℝ)+1)) := by
    let P := ∑ n ∈ range N, z^(n+1) * ((1/((n : ℝ)+1) : ℝ) : ℂ)
    have h₁ : ‖(1-z)*(L-P)‖ ≤ 2*(1/((N : ℝ)+1)) := dirichlet_estimate x hx hx' N
    have h₂ : ‖(1-z)*(M-P)‖ ≤ 2*(1/((N : ℝ)+1)) := radial_estimate z (phase_norm x) cut N
    rw [show (1-z)*(L-M) = (1-z)*(L-P) - (1-z)*(M-P) by ring]
    linarith only [norm_sub_le ((1-z)*(L-P)) ((1-z)*(M-P)),h₁,h₂]
  have limit : Tendsto (fun n : ℕ ↦ 4*(1/((n : ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  have zero := le_of_tendsto_of_tendsto' tendsto_const_nhds limit estimate
  have ne : (1-z) ≠ 0 := fun h ↦ cut.ne' (congrArg Complex.re h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm zero (norm_nonneg _)))).resolve_left ne)

end CohenLenstraWork.ExponentialZetaBoundary
