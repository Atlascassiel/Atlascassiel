import QuadraticFieldUnits

/-!
# A finite Fourier evaluation suffices for the registered class number identity

For the exact constructed character, the field's constants in the
residue at one are now explicit. Its value at one has the required
size exactly when the registered half-period class number formula holds.
-/

namespace CohenLenstraWork.QuadraticAnalyticFirstMoment

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.QuadraticRegisteredCharacter
open CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.HalfPeriodMoment
open CohenLenstraWork.QuadraticExcessFirstMoment CohenLenstraWork.QuadraticFieldUnits
open scoped NumberField

/-- The remaining statement involves only the registered character and a finite sum. -/
def FiniteCharacterValue : Prop :=
  ∀ (d : ℤ) (hs : Squarefree d) (hd : d < 0),
    let D := quadFundDisc d
    letI : NeZero D.natAbs := ⟨modulus_ne_zero d hd⟩
    ‖(character d hs hd).LFunction 1‖ =
      Real.pi * ((firstMoment D.natAbs (symbol D)).natAbs : ℝ) /
        ((D.natAbs : ℝ) * Real.sqrt (D.natAbs : ℝ))

theorem cancel_constants (h m w q r : ℝ) (hw : w ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    2*Real.pi*h/(w*r) = Real.pi*m/(q*r) ↔ w*m=2*q*h := by
  rw [div_eq_div_iff (mul_ne_zero hw hr) (mul_ne_zero hq hr)]
  calc
    2*Real.pi*h*(q*r) = Real.pi*m*(w*r) ↔
      (Real.pi*r)*(2*q*h) = (Real.pi*r)*(w*m) := by
        constructor <;> intro e <;> linear_combination e
    _ ↔ _ := by rw [mul_right_inj' (mul_ne_zero Real.pi_ne_zero hr)]; exact eq_comm

private theorem value_iff_moment (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    let D := quadFundDisc d
    let q := D.natAbs
    let m := (firstMoment q (symbol D)).natAbs
    let h := Nat.card (ClassGroup (𝓞 (K d)))
    letI : NeZero q := ⟨modulus_ne_zero d hd⟩
    ‖(character d Fact.out hd).LFunction 1‖ = Real.pi*(m : ℝ)/((q : ℝ)*Real.sqrt q) ↔
      rootsFactor d*(m : ℤ) = 2*(q : ℤ)*h := by
  dsimp only
  let q := (quadFundDisc d).natAbs
  let m := (firstMoment q (symbol (quadFundDisc d))).natAbs
  let h := Nat.card (ClassGroup (𝓞 (K d)))
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  have qp : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (modulus_ne_zero d hd))
  have wp : (0 : ℝ) < rootsFactor d := by unfold rootsFactor; split_ifs <;> norm_num
  have sp := Real.sqrt_pos.mpr qp
  rw [character_lvalue_explicit d hd,Complex.norm_real,Real.norm_eq_abs]
  change |2*Real.pi*(h : ℝ)/((rootsFactor d : ℝ)*Real.sqrt q)| = _ ↔ _
  rw [abs_of_nonneg (by positivity),cancel_constants (h : ℝ) (m : ℝ) _ (q : ℝ) _ wp.ne' qp.ne' sp.ne']
  norm_cast
  simp [m,q,h]

theorem registered_h1_iff_finite_value :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 ↔
      FiniteCharacterValue := by
  rw [registered_h1_iff_absolute]
  constructor <;> intro hypothesis d hs hd <;>
    let _ : Fact (Squarefree d) := ⟨hs⟩ <;> let _ : Fact (d ≠ 1) := ⟨by omega⟩
  · exact (value_iff_moment d hd).mpr (hypothesis d hs hd)
  · exact (value_iff_moment d hd).mp (hypothesis d hs hd)

end CohenLenstraWork.QuadraticAnalyticFirstMoment
