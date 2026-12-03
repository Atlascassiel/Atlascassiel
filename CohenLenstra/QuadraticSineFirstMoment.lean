import QuadraticCharacterFourier

/-!
# The sine boundary value implies the registered class number identity

The even cosine part cancels by reflection. The constant in the
sine boundary value cancels by the zero character sum. What remains
is exactly the registered integer first moment.
-/

namespace CohenLenstraWork.QuadraticSineFirstMoment

open Complex HurwitzZeta NumberField ZMod DirichletCharacter Finset
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticCharacterParity
open CohenLenstraWork.QuadraticCharacterConductor CohenLenstraWork.QuadraticCharacterFourier
open CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.HalfPeriodMoment
open CohenLenstraWork.QuadraticAnalyticFirstMoment

def SineBoundary : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → sinZeta (x : UnitAddCircle) 1 = (Real.pi * (1/2-x) : ℝ)

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem cosine_cancels (ho : χ.Odd) :
    ∑ j : ZMod q, χ j * cosZeta (toAddCircle j) 1 = 0 := by
  let t := ∑ j : ZMod q, χ j * cosZeta (toAddCircle j) 1
  have e : t = -t := by
    dsimp [t]
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (.neg _) _ _ fun j ↦ ?_
    simp only [Equiv.neg_apply,ho.to_fun j,map_neg,cosZeta_neg,neg_mul,neg_neg]
  change t = 0
  linear_combination e/2

theorem gauss_mul_lvalue_sine (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    gaussSum χ stdAddChar * χ.LFunction 1 =
      I * ∑ j : ZMod q, χ j * sinZeta (toAddCircle j) 1 := by
  have e := fourier_value_at_one hp ho hq
  simp only [expZeta,map_neg,cosZeta_neg,sinZeta_neg,mul_neg,mul_add,sum_add_distrib,
    cosine_cancels ho,zero_add,sum_neg_distrib] at e
  rw [mul_sum]
  convert congrArg Neg.neg e using 1
  · ring
  · simp only [neg_neg]
    apply sum_congr rfl
    intro j _
    ring

theorem weighted_sine (boundary : SineBoundary) (ho : χ.Odd) (hn : χ ≠ 1) :
    ∑ j : ZMod q, χ j * sinZeta (toAddCircle j) 1 =
      -((Real.pi : ℂ) / (q : ℂ)) * ∑ j : ZMod q, χ j * (j.val : ℂ) := by
  have term (j : ZMod q) : χ j * sinZeta (toAddCircle j) 1 =
      ((Real.pi : ℂ)/2) * χ j - ((Real.pi : ℂ)/(q : ℂ)) * (χ j * (j.val : ℂ)) := by
    by_cases hj : j = 0
    · subst j
      have h := ho.to_fun 0
      simp only [neg_zero] at h
      have z : χ 0 = 0 := by linear_combination h/2
      simp [z]
    · have pv : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj (by rw [← ZMod.natCast_zmod_val j,h,Nat.cast_zero]))
      have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
      rw [toAddCircle_apply,boundary _ (div_pos (by exact_mod_cast pv) qp)
        ((div_lt_one qp).mpr (by exact_mod_cast j.val_lt))]
      push_cast
      ring
  simp only [term,sum_sub_distrib,← mul_sum,MulChar.sum_eq_zero_of_ne_one hn,mul_zero,
    zero_sub,neg_mul]

theorem registered_weighted_sum (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    let q := (quadFundDisc d).natAbs
    letI : NeZero q := ⟨modulus_ne_zero d hd⟩
    ∑ j : ZMod q, character d hs hd j * (j.val : ℂ) =
      (firstMoment q (symbol (quadFundDisc d)) : ℂ) := by
  let q := (quadFundDisc d).natAbs
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  let e : Fin q ≃ ZMod q :=
    ⟨fun n ↦ (n.val : ZMod q),fun j ↦ ⟨j.val,j.val_lt⟩,
     fun n ↦ Fin.ext (ZMod.val_natCast_of_lt n.isLt),fun j ↦ ZMod.natCast_zmod_val j⟩
  dsimp only
  rw [firstMoment,Int.cast_sum,← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
  change character d hs hd j * (j.val : ℂ) = ((j.val : ℤ) * symbol (quadFundDisc d) j.val : ℤ)
  rw [Int.cast_mul,Int.cast_natCast,← character_nat d hs hd,ZMod.natCast_zmod_val,mul_comm]

theorem finite_value_of_sine (boundary : SineBoundary) : FiniteCharacterValue := by
  intro d hs hd
  let q := (quadFundDisc d).natAbs
  let χ := character d hs hd
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  let S := firstMoment q (symbol (quadFundDisc d))
  have hp := character_primitive d hs hd
  have ho := character_odd d hs hd
  have eq := gauss_mul_lvalue_sine hp ho (character_quadratic d hs hd)
  rw [weighted_sine boundary ho (character_nontrivial d hs hd), registered_weighted_sum] at eq
  have eqn := congrArg norm eq
  simp only [norm_mul,registered_gauss_norm,Complex.norm_I,one_mul,norm_neg,norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,Complex.norm_natCast,
    Complex.norm_intCast] at eqn
  change ‖χ.LFunction 1‖ = Real.pi*(S.natAbs : ℝ)/((q : ℝ)*Real.sqrt q)
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have sp := Real.sqrt_pos.mpr qp
  rw [eq_div_iff (mul_pos qp sp).ne']
  change Real.sqrt (q : ℝ) * ‖χ.LFunction 1‖ = Real.pi / (q : ℝ) * |(S : ℝ)| at eqn
  rw [show (S.natAbs : ℝ) = |(S : ℝ)| by simp]
  field_simp [qp.ne'] at eqn
  linarith only [eqn]

theorem registered_h1_of_sine (boundary : SineBoundary) :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 :=
  registered_h1_iff_finite_value.mpr (finite_value_of_sine boundary)

end CohenLenstraWork.QuadraticSineFirstMoment
