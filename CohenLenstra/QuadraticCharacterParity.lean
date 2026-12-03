import QuadraticAnalyticFirstMoment

/-!
# Signs of the registered character

At the residue -1, reciprocity gives -1 for each of the three
possible shapes of the discriminant. On units, integrality and
multiplicativity force the values to be 1 or -1.
-/

namespace CohenLenstraWork.QuadraticCharacterParity

open NumberField ZMod CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.QuadraticIdealCoefficients
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticExcessFirstMoment

private theorem jacobi_before_multiple (b s : ℕ) (hb : 0 < b*s) (hs : Odd s) :
    jacobiSym ((b*s-1 : ℕ) : ℤ) s = χ₄ (s : ZMod 4) := by
  rw [← jacobiSym.at_neg_one hs]
  apply jacobiSym.mod_left'
  rw [Nat.cast_sub (by omega : 1 ≤ b*s),Nat.cast_mul,Nat.cast_one]
  simp [sub_eq_add_neg]

theorem last_symbol (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    symbol (quadFundDisc d) ((quadFundDisc d).natAbs-1) = -1 := by
  rcases conductor_cases d hs hd with ⟨s,h,he⟩|⟨s,h,he⟩|⟨s,h,he⟩
  · rw [he]
    simp only [Int.natAbs_neg,Int.natAbs_natCast,odd_reflect s 1 h (by omega),symbol_one]
  · have odd : Odd s := Nat.odd_iff.mpr (by omega)
    rw [he, four_conductor _ _ h]
    norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
    rw [jacobi_before_multiple 4 s (by omega) odd,χ₄_nat_one_mod_four h,mul_one,
      χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  · have ho := Nat.odd_iff.mp h
    rw [he]
    norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
    rcases (show s%4=1 ∨ s%4=3 by omega) with h1|h3
    · rw [eight_conductor_one _ _ h1,jacobi_before_multiple 8 s (by omega) h,
        χ₄_nat_one_mod_four h1,mul_one,χ₈'_nat_eq_if_mod_eight]
      split_ifs <;> omega
    · rw [eight_conductor_three _ _ h3,jacobi_before_multiple 8 s (by omega) h,
        χ₄_nat_three_mod_four h3,χ₈_nat_eq_if_mod_eight]
      split_ifs <;> omega

theorem character_odd (d : ℤ) (hs : Squarefree d) (hd : d < 0) : (character d hs hd).Odd := by
  let q := (quadFundDisc d).natAbs
  have pos : 0 < q := Nat.pos_of_ne_zero (modulus_ne_zero d hd)
  have rep : ((q-1 : ℕ) : ZMod q) = -1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
  change character d hs hd (-1) = -1
  rw [← rep,character_nat,last_symbol d hs hd]
  norm_num

theorem character_quadratic (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (character d hs hd).IsQuadratic := by
  intro z
  by_cases unit : IsUnit z
  · obtain ⟨u,rfl⟩ := unit
    let a := symbol (quadFundDisc d) u.val.val
    let b := symbol (quadFundDisc d) u.inv.val
    have h : a*b=1 := by
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_mul,Int.cast_one]
      change character d hs hd u.val * character d hs hd u.inv = 1
      rw [← map_mul,u.val_inv,map_one]
    have hu : IsUnit a := ⟨⟨a,b,h,(mul_comm _ _).trans h⟩,rfl⟩
    change (a : ℂ)=0 ∨ (a : ℂ)=1 ∨ (a : ℂ) = -1
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  · exact .inl (MulChar.map_nonunit _ unit)

theorem character_self_inverse (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (character d hs hd)⁻¹ = character d hs hd := (character_quadratic d hs hd).inv

end CohenLenstraWork.QuadraticCharacterParity
