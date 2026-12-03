import QuadraticFieldDiscriminant

/-!
# The roots of unity in the registered field

An integral unit has norm one. Completing the square in its two
coordinates bounds both by one in absolute value. The nine candidate
points give six units at discriminant -3, four at -4, and two elsewhere.
-/

namespace CohenLenstraWork.QuadraticFieldUnits

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticFieldDiscriminant
open CohenLenstraWork.QuadraticExcessFirstMoment
open scoped NumberField

def normForm (d x y : ℤ) : ℤ := x^2+U d*x*y+V d*y^2

private theorem norm_form (d : ℤ) (z : A d) : z.norm = normForm d z.re z.im := by
  simp only [QuadraticAlgebra.norm_def,normForm]
  ring

private theorem discriminant_bound (d : ℤ) (hd : d < 0) : quadFundDisc d ≤ -3 := by
  unfold quadFundDisc
  split_ifs <;> omega

private theorem form_identity (d x y : ℤ) :
    (2*x+U d*y)^2+(-quadFundDisc d)*y^2=4*normForm d x y := by
  rw [← generator_discriminant,normForm]
  ring

private theorem form_nonneg (d : ℤ) (hd : d < 0) (x y : ℤ) : 0 ≤ normForm d x y := by
  have pos : 0 ≤ -quadFundDisc d := by have := discriminant_bound d hd; omega
  nlinarith only [form_identity d x y,sq_nonneg (2*x+U d*y),mul_nonneg pos (sq_nonneg y)]

theorem unit_norm_one (d : ℤ) (hd : d < 0) (x : (A d)ˣ) : x.val.norm=1 := by
  have un := x.isUnit.map (QuadraticAlgebra.norm (R := ℤ))
  rcases Int.isUnit_iff.mp un with h|h
  · exact h
  · have nn := form_nonneg d hd x.val.re x.val.im
    rw [← norm_form] at nn
    omega

private def normOneEquiv (d : ℤ) (hd : d < 0) : (A d)ˣ ≃ {z : A d // z.norm=1} where
  toFun x := ⟨x.val,unit_norm_one d hd x⟩
  invFun x :=
    let h : x.val*star x.val=1 := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,x.property,map_one]
    ⟨x.val,star x.val,h,(mul_comm _ _).trans h⟩
  left_inv _ := Units.ext rfl
  right_inv _ := rfl

theorem unit_coordinate_bounds (d : ℤ) (hd : d < 0) (x y : ℤ) (h : normForm d x y=1) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) := by
  have disc := discriminant_bound d hd
  have id := form_identity d x y
  rw [h] at id
  have hy1 : 3*y^2 ≤ 4 := by
    nlinarith only [id,sq_nonneg (2*x+U d*y),mul_nonneg (show 0≤ -quadFundDisc d-3 by omega) (sq_nonneg y)]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (y+1),sq_nonneg (y-1)]
  let z := 2*x+U d*y
  have hz2 : z^2 ≤ 4 := by
    nlinarith only [id,mul_nonneg (show 0≤ -quadFundDisc d by omega) (sq_nonneg y)]
  have hz : -2 ≤ z ∧ z ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg (z+2),sq_nonneg (z-2)]
  dsimp [z,U] at hz
  split_ifs at hz <;> simp at hz <;> omega

private def digit (i : Fin 3) : ℤ := (i.val : ℤ)-1
private def index (x : ℤ) (h : -1 ≤ x ∧ x ≤ 1) : Fin 3 := ⟨(x+1).toNat,by omega⟩
private theorem digit_index (x : ℤ) (h : -1 ≤ x ∧ x ≤ 1) : digit (index x h) = x := by
  dsimp [digit,index]; omega

private abbrev Grid (d : ℤ) := {ij : Fin 3 × Fin 3 // normForm d (digit ij.1) (digit ij.2)=1}

private def gridEquiv (d : ℤ) (hd : d < 0) : {z : A d // z.norm=1} ≃ Grid d where
  toFun z :=
    let f := (norm_form d z.val).symm.trans z.property
    let h := unit_coordinate_bounds d hd _ _ f
    ⟨(index z.val.re h.1,index z.val.im h.2),by simpa only [digit_index] using f⟩
  invFun v := ⟨⟨digit v.val.1,digit v.val.2⟩,(norm_form _ _).trans v.property⟩
  left_inv z := by
    have h := unit_coordinate_bounds d hd _ _ ((norm_form d z.val).symm.trans z.property)
    exact Subtype.ext (QuadraticAlgebra.ext (digit_index _ h.1) (digit_index _ h.2))
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp [index,digit] <;> omega

private theorem ordinary_form (d : ℤ) (hd : d < 0) (h1 : d ≠ -1) (h3 : d ≠ -3) (x y : ℤ) :
    normForm d x y = 1 ↔ y=0 ∧ x^2=1 := by
  constructor
  · intro h
    have disc : quadFundDisc d ≤ -5 := by unfold quadFundDisc; split_ifs <;> omega
    have id := form_identity d x y
    rw [h] at id
    have small : 5*y^2 ≤ 4 := by
      nlinarith only [id,sq_nonneg (2*x+U d*y),mul_nonneg (show 0 ≤ -quadFundDisc d-5 by omega) (sq_nonneg y)]
    have yz : y=0 := by by_contra hn; have := pow_ne_zero 2 hn; have := sq_nonneg y; omega
    exact ⟨yz,by simpa [normForm,yz] using h⟩
  · rintro ⟨rfl,hs⟩
    simpa [normForm] using hs

private theorem grid_card (d : ℤ) (hd : d < 0) :
    Nat.card (Grid d) = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  by_cases h1 : d = -1
  · subst d
    rw [Nat.card_eq_fintype_card]
    decide
  by_cases h3 : d = -3
  · subst d
    rw [Nat.card_eq_fintype_card]
    decide
  rw [if_neg h1,if_neg h3]
  let ordinary := {ij : Fin 3 × Fin 3 // digit ij.2=0 ∧ digit ij.1^2=1}
  have eq : Grid d ≃ ordinary := Equiv.subtypeEquivRight fun _ ↦ ordinary_form d hd h1 h3 _ _
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card]
  decide

theorem field_torsion_order (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    Units.torsionOrder (K d) = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  let e := ((_root_.Units.mapEquiv (ringOfIntegersEquiv d).symm.toMulEquiv).toEquiv.trans
    (normOneEquiv d hd)).trans (gridEquiv d hd)
  let _ : Finite (𝓞 (K d))ˣ := Finite.of_equiv _ e.symm
  let allUnits : Units.torsion (K d) ≃ (𝓞 (K d))ˣ :=
    { toFun := (↑)
      invFun := fun x ↦ ⟨x,isOfFinOrder_of_finite x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr (allUnits.trans e)).trans (grid_card d hd)

theorem character_lvalue_explicit (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    (character d Fact.out hd).LFunction 1 =
      ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        ((rootsFactor d : ℝ) * Real.sqrt ((quadFundDisc d).natAbs : ℝ)) : ℝ) := by
  have e := character_lvalue_discriminant d hd
  rw [field_torsion_order d hd] at e
  have absD : |(quadFundDisc d : ℝ)| = ((quadFundDisc d).natAbs : ℝ) := by
    calc |(quadFundDisc d : ℝ)| = ((|quadFundDisc d| : ℤ) : ℝ) := Int.cast_abs.symm
         _ = (((quadFundDisc d).natAbs : ℤ) : ℝ) :=
           congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs (quadFundDisc d)).symm
         _ = _ := by simp
  rw [absD] at e
  unfold rootsFactor
  split_ifs at e ⊢ <;> simpa using e

end CohenLenstraWork.QuadraticFieldUnits
