import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# The finite-field trace count in the local prime law

Factoring the difference of two squares counts all trace and square-root
pairs. The resulting character sum gives the two unramified cells.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators

private theorem trace_factors {F : Type*} [Field F] {c h y : F}
    (hy : y^2 = h^2-c) : (h-y)*(h+y) = c := by
  linear_combination -hy

private theorem trace_factor_nonzero {F : Type*} [Field F] {c h y : F}
    (hc : c ≠ 0) (hy : y^2 = h^2-c) : h-y ≠ 0 := by
  intro hz
  apply hc
  rw [← trace_factors hy,hz,zero_mul]

/-- A nonzero factor determines both a trace and a square root. -/
def traceFactorEquiv {F : Type*} [Field F] (c : F) (hc : c ≠ 0) (h₂ : (2 : F) ≠ 0) :
    {z : F × F // z.2^2 = z.1^2-c} ≃ Fˣ where
  toFun z := Units.mk0 (z.val.1-z.val.2) (trace_factor_nonzero hc z.property)
  invFun z := ⟨⟨((z : F)+c/z)/2,(c/z-(z : F))/2⟩,by
    change ((c/(z : F)-z)/2)^2 = (((z : F)+c/z)/2)^2-c
    field_simp [h₂,z.ne_zero]
    ring⟩
  left_inv := by
    rintro ⟨⟨h,y⟩,hy⟩
    have hd : c/(h-y) = h+y := (div_eq_iff (trace_factor_nonzero hc hy)).mpr
      (by simpa only [mul_comm] using (trace_factors hy).symm)
    apply Subtype.ext
    change ((h-y+c/(h-y))/2,(c/(h-y)-(h-y))/2) = (h,y)
    rw [hd]
    apply Prod.ext <;> apply (div_eq_iff h₂).mpr <;> ring
  right_inv := by
    intro z
    apply Units.ext
    change ((z : F)+c/z)/2-(c/z-(z : F))/2 = z
    field_simp [h₂,z.ne_zero]
    ring

theorem quadratic_char_trace_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2)
    (c : F) (hc : c ≠ 0) : (∑ h : F, quadraticChar F (h^2-c)) = -1 := by
  classical
  let e : (Σ h : F, {y : F // y^2 = h^2-c}) ≃ {z : F × F // z.2^2 = z.1^2-c} :=
    { toFun := fun z => ⟨⟨z.1,z.2.val⟩,z.2.property⟩
      invFun := fun z => ⟨z.val.1,⟨z.val.2,z.property⟩⟩
      left_inv := by rintro ⟨h,⟨y,hy⟩⟩; rfl
      right_inv := by rintro ⟨⟨h,y⟩,hy⟩; rfl }
  have count : (∑ h : F, Fintype.card {y : F // y^2 = h^2-c}) = Fintype.card Fˣ := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (e.trans (traceFactorEquiv c hc (Ring.two_ne_zero hF)))
  have roots (h : F) : (Fintype.card {y : F // y^2 = h^2-c} : ℤ) =
      quadraticChar F (h^2-c)+1 := by
    rw [← quadraticChar_card_sqrts hF (h^2-c),Set.toFinset_card]
    exact congrArg (fun n : ℕ => (n : ℤ)) (Fintype.card_congr (Equiv.refl _))
  have total := congrArg (fun n : ℕ => (n : ℤ)) count
  simp only [Nat.cast_sum,roots,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Fintype.card_units] at total
  have pos := Fintype.card_pos (α := F)
  omega

end Syxtek.CohenLenstra
