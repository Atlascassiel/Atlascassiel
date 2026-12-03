import ExponentialZetaBoundary
import QuadraticSineFirstMoment

/-!
# The first sine value and the registered class number theorem

At an interior point x of the unit interval, the principal argument of
1 - exp(2πix) is πx - π/2. Reflection conjugates the logarithm.
The resulting sine value closes the registered half-period class
number identity for every negative squarefree radicand.
-/

namespace CohenLenstraWork.QuadraticClassNumberIdentity

open Complex Real HurwitzZeta
open scoped ComplexConjugate
open CohenLenstraWork.ExponentialZetaBoundary CohenLenstraWork.QuadraticSineFirstMoment

theorem phase_reflect (x : ℝ) : phase (1-x) = conj (phase x) := by
  apply Complex.ext
  · simp only [phase,exp_ofReal_mul_I_re,conj_re,show 2*π*(1-x) = 2*π-2*π*x by ring,
      Real.cos_two_pi_sub]
  · simp only [phase,exp_ofReal_mul_I_im,conj_im,show 2*π*(1-x) = 2*π-2*π*x by ring,
      Real.sin_two_pi_sub]

theorem phase_argument (x : ℝ) (hx : 0<x) (hx' : x<1) :
    (1-phase x).arg = π*x - π/2 := by
  let t := π*x
  have ht : 0<t := mul_pos Real.pi_pos hx
  have ht' : t<π := by simpa [t] using mul_lt_mul_of_pos_left hx' Real.pi_pos
  have polar : 1-phase x = ((2*Real.sin t : ℝ) : ℂ) *
      (Complex.cos (t-π/2 : ℝ) + Complex.sin (t-π/2 : ℝ)*I) := by
    apply Complex.ext
    · simp only [phase,sub_re,one_re,exp_ofReal_mul_I_re,show 2*π*x = 2*t by dsimp [t]; ring,
        re_ofReal_mul,add_re,mul_I_re,cos_ofReal_re,sin_ofReal_im,neg_zero,add_zero,
        Real.cos_two_mul,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_add]
      nlinarith only [Real.sin_sq_add_cos_sq t]
    · simp only [phase,sub_im,one_im,exp_ofReal_mul_I_im,show 2*π*x = 2*t by dsimp [t]; ring,
        im_ofReal_mul,add_im,mul_I_im,cos_ofReal_im,sin_ofReal_re,Real.sin_two_mul,Real.sin_sub,
        Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub,zero_add]
      ring
  rw [polar]
  exact arg_mul_cos_add_sin_mul_I (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ht ht'))
    ⟨by dsimp [t] at *; linarith [Real.pi_pos],by dsimp [t] at *; linarith [Real.pi_pos]⟩

theorem sine_boundary : SineBoundary := by
  intro x hx hx'
  have mirror : ((1-x : ℝ) : UnitAddCircle) = -(x : UnitAddCircle) := by
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
  have gap := phase_real_gap x hx hx'
  have cut := slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (Or.inl gap))
  rw [sinZeta_eq,← mirror,expZeta_one x hx hx',expZeta_one (1-x) (by linarith) (by linarith),
    phase_reflect,show 1-conj (phase x) = conj (1-phase x) by simp,log_conj _ cut,
    ← map_neg,← Complex.im_eq_sub_conj,neg_im,log_im,phase_argument x hx hx']
  norm_cast
  ring

theorem finite_character_value : CohenLenstraWork.QuadraticAnalyticFirstMoment.FiniteCharacterValue :=
  finite_value_of_sine sine_boundary

theorem registered_class_number_identity :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 :=
  registered_h1_of_sine sine_boundary

end CohenLenstraWork.QuadraticClassNumberIdentity
