import QuadraticRegisteredCharacter

/-!
# The field discriminant in the analytic class number formula

The integral basis already identified for the registered field gives
discriminant u²−4v by the determinant of its trace pairing.
-/

namespace CohenLenstraWork.QuadraticFieldDiscriminant

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticRegisteredCharacter
open scoped NumberField

private noncomputable abbrev basis (u v : ℤ) := QuadraticAlgebra.basis (-v) u

private theorem basis_zero (u v : ℤ) : basis u v 0 = (1 : Order u v) := by
  apply (basis u v).repr.injective
  ext i
  rw [Module.Basis.repr_self]
  fin_cases i <;> simp [basis] <;> rfl

private theorem basis_one (u v : ℤ) : basis u v 1 = (⟨0,1⟩ : Order u v) := by
  apply (basis u v).repr.injective
  ext i
  rw [Module.Basis.repr_self]
  fin_cases i <;> simp [basis]

theorem order_trace (u v : ℤ) (x : Order u v) :
    Algebra.trace ℤ (Order u v) x = 2*x.re+u*x.im := by
  rw [Algebra.trace_eq_matrix_trace (basis u v),Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,basis_zero,basis_one,mul_one]
  simp [basis]
  ring

theorem order_discriminant (u v : ℤ) : Algebra.discr ℤ (QuadraticAlgebra.basis (-v) u) = u^2-4*v := by
  change Algebra.discr ℤ (basis u v) = _
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basis_zero,basis_one,order_trace]
  simp [show (1 : Order u v).re=1 from rfl,show (1 : Order u v).im=0 from rfl]
  ring

theorem field_discriminant (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    discr (K d) = quadFundDisc d := by
  let e : A d ≃ₐ[ℤ] 𝓞 (K d) := AlgEquiv.ofRingEquiv (f := ringOfIntegersEquiv d) (by simp)
  let b := basis (U d) (V d)
  rw [← NumberField.discr_eq_discr _ (b.map e.toLinearEquiv)]
  change Algebra.discr ℤ (e ∘ b) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv,order_discriminant,generator_discriminant]

theorem character_lvalue_discriminant (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    (character d Fact.out hd).LFunction 1 =
      ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(quadFundDisc d : ℝ)|) : ℝ) := by
  simpa only [field_discriminant] using character_lvalue d hd

end CohenLenstraWork.QuadraticFieldDiscriminant
