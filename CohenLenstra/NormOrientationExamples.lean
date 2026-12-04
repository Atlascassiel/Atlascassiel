import SmallIdealClassEquality

/-! Two primitive ideals of norm six in the same field can have different torsion behavior. -/

namespace CohenLenstraWork.NormOrientationExamples

open SmallIdealClassEquality QuadraticIntegralCoordinates
open scoped NumberField

private theorem bounds_of_sq {z m : ℤ} (hm : 0 ≤ m) (hz : z^2 < (m+1)^2) :
    -m ≤ z ∧ z ≤ m := by
  apply abs_le.mp
  by_contra! h
  have hi : m+1 ≤ |z| := by omega
  have hs := mul_self_le_mul_self (by omega : 0 ≤ m+1) hi
  nlinarith only [hs,hz,sq_abs z]

set_option maxRecDepth 24000 in
private theorem finite479 : ∀ x ∈ Finset.Icc (-100 : ℤ) 100, ∀ y ∈ Finset.Icc (-8 : ℤ) 8,
    x^2+x*y+120*y^2=7776 → ¬ (6 : ℤ) ∣ x+y := by decide

set_option maxRecDepth 24000 in
private theorem finite239 : ∀ x ∈ Finset.Icc (-20 : ℤ) 20, ∀ y ∈ Finset.Icc (-1 : ℤ) 1,
    x^2+x*y+60*y^2=216 → ¬ (6 : ℤ) ∣ x+3*y := by decide

private instance : Fact (Squarefree (-479 : ℤ)) :=
  ⟨(Int.prime_iff_natAbs_prime.mpr (by change Nat.Prime 479; norm_num)).squarefree⟩
private instance : Fact ((-479 : ℤ) ≠ 1) := ⟨by decide⟩
private instance : Fact (Squarefree (-239 : ℤ)) :=
  ⟨(Int.prime_iff_natAbs_prime.mpr (by change Nat.Prime 239; norm_num)).squarefree⟩
private instance : Fact ((-239 : ℤ) ≠ 1) := ⟨by decide⟩

def fifthYes : Primitive (-479) := ⟨6,2,by decide,by decide⟩
def fifthNo : Primitive (-479) := ⟨6,0,by decide,by decide⟩
def thirdYes : Primitive (-239) := ⟨6,0,by decide,by decide⟩
def thirdNo : Primitive (-239) := ⟨6,2,by decide,by decide⟩

theorem same_norm_different_fifth_powers :
    fifthYes.a = fifthNo.a ∧ (ClassGroup.mk0 fifthYes.ideal)^5=1 ∧
      (ClassGroup.mk0 fifthNo.ideal)^5≠1 := by
  refine ⟨rfl,(pow_eq_one_iff (by decide) fifthYes 5).mpr ⟨87,1,by decide,?_⟩,?_⟩
  · intro k hk
    interval_cases k <;> decide
  · intro h
    obtain ⟨x,y,eq,fit⟩ := (pow_eq_one_iff (by decide) fifthNo 5).mp h
    have eqn : x^2+x*y+120*y^2=7776 := by simpa [fifthNo,normValue,U,V] using eq
    have id : (2*x+y)^2+479*y^2 = 31104 := by nlinarith only [eqn]
    have hy := bounds_of_sq (z:=y) (m:=8) (by decide) (by nlinarith only [id,sq_nonneg (2*x+y)])
    have hz := bounds_of_sq (z:=2*x+y) (m:=176) (by decide) (by nlinarith only [id,sq_nonneg y])
    have vx : x ∈ Finset.Icc (-100 : ℤ) 100 := Finset.mem_Icc.mpr (by omega)
    have vy : y ∈ Finset.Icc (-8 : ℤ) 8 := Finset.mem_Icc.mpr hy
    have first := (fit 1 (by decide)).2
    change (6 : ℤ)^1 ∣ ((⟨x,y⟩ : A (-479))*(⟨0,1⟩ : A (-479))^1).im at first
    rw [pow_one,pow_one] at first
    change (6 : ℤ) ∣ x*1+y*0+U (-479)*y*1 at first
    have div : (6 : ℤ) ∣ x+y := by
      convert first using 1
      norm_num [U]
    exact finite479 x vx y vy eqn div

theorem same_norm_different_third_powers :
    thirdYes.a = thirdNo.a ∧ (ClassGroup.mk0 thirdYes.ideal)^3=1 ∧
      (ClassGroup.mk0 thirdNo.ideal)^3≠1 := by
  refine ⟨rfl,(pow_eq_one_iff (by decide) thirdYes 3).mpr ⟨-13,1,by decide,?_⟩,?_⟩
  · intro k hk
    interval_cases k <;> decide
  · intro h
    obtain ⟨x,y,eq,fit⟩ := (pow_eq_one_iff (by decide) thirdNo 3).mp h
    have eqn : x^2+x*y+60*y^2=216 := by simpa [thirdNo,normValue,U,V] using eq
    have id : (2*x+y)^2+239*y^2=864 := by nlinarith only [eqn]
    have hy := bounds_of_sq (z:=y) (m:=1) (by decide) (by nlinarith only [id,sq_nonneg (2*x+y)])
    have hz := bounds_of_sq (z:=2*x+y) (m:=29) (by decide) (by nlinarith only [id,sq_nonneg y])
    have vx : x ∈ Finset.Icc (-20 : ℤ) 20 := Finset.mem_Icc.mpr (by omega)
    have vy : y ∈ Finset.Icc (-1 : ℤ) 1 := Finset.mem_Icc.mpr hy
    have first := (fit 1 (by decide)).2
    change (6 : ℤ)^1 ∣ ((⟨x,y⟩ : A (-239))*(⟨2,1⟩ : A (-239))^1).im at first
    rw [pow_one,pow_one] at first
    change (6 : ℤ) ∣ x*1+y*2+U (-239)*y*1 at first
    have div : (6 : ℤ) ∣ x+3*y := by
      convert first using 1
      norm_num [U]
      ring
    exact finite239 x vx y vy eqn div

end CohenLenstraWork.NormOrientationExamples
