import QuadraticCharacterConductor
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.ZMod

/-!
# The Gauss sum at the registered discriminant

Fourier inversion determines the square of the Gauss sum at a
composite conductor as well as at a prime conductor.
-/

namespace CohenLenstraWork.QuadraticCharacterFourier

open NumberField ZMod DirichletCharacter CohenLenstraWork.QuadraticRegisteredCharacter
open CohenLenstraWork.QuadraticCharacterParity CohenLenstraWork.QuadraticCharacterConductor

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem dft_odd_quadratic (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    dft (χ : ZMod q → ℂ) = (-gaussSum χ stdAddChar) • (χ : ZMod q → ℂ) := by
  funext k
  rw [hp.fourierTransform_eq_inv_mul_gaussSum,hq.inv,ho.to_fun k,Pi.smul_apply,smul_eq_mul]
  ring

theorem gauss_square (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    gaussSum χ stdAddChar ^ 2 = -(q : ℂ) := by
  have h := congrFun (dft_dft (χ : ZMod q → ℂ)) 1
  rw [dft_odd_quadratic hp ho hq,dft_const_smul,dft_odd_quadratic hp ho hq] at h
  simp only [Pi.smul_apply,smul_eq_mul,map_one,mul_one] at h
  change (-gaussSum χ stdAddChar) * (-gaussSum χ stdAddChar) = (q : ℂ) * χ (-1) at h
  rw [show χ (-1) = -1 from ho] at h
  linear_combination h

theorem gauss_norm (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt q := by
  have h := congrArg norm (gauss_square hp ho hq)
  simpa only [norm_pow,norm_neg,Complex.norm_natCast,Real.sqrt_sq (norm_nonneg _)] using
    congrArg Real.sqrt h

theorem registered_gauss_square (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    gaussSum (character d hs hd) stdAddChar ^ 2 = -((quadFundDisc d).natAbs : ℂ) := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  exact gauss_square (character_primitive d hs hd) (character_odd d hs hd) (character_quadratic d hs hd)

theorem registered_gauss_norm (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    ‖gaussSum (character d hs hd) stdAddChar‖ = Real.sqrt (quadFundDisc d).natAbs := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  exact gauss_norm (character_primitive d hs hd) (character_odd d hs hd) (character_quadratic d hs hd)

theorem fourier_value_at_one (hp : χ.IsPrimitive) (ho : χ.Odd) (hq : χ.IsQuadratic) :
    -gaussSum χ stdAddChar * χ.LFunction 1 =
    ∑ j : ZMod q, χ j * HurwitzZeta.expZeta (toAddCircle (-j)) 1 := by
  have zero : χ 0 = 0 := by
    have h := ho.to_fun 0
    simp only [neg_zero] at h
    linear_combination h / 2
  rw [← LFunction_dft _ (.inl zero),dft_odd_quadratic hp ho hq]
  simp only [DirichletCharacter.LFunction,ZMod.LFunction,Pi.smul_apply,smul_eq_mul,
    mul_assoc,← Finset.mul_sum]
  ring

end CohenLenstraWork.QuadraticCharacterFourier
