import QuadraticIdealDivisorSum
import QuadraticExcessFirstMoment

/-!
# The complex Dirichlet character of the registered imaginary quadratic field

The integer symbol depends only on the residue modulo the absolute
fundamental discriminant. It vanishes on nonunits, and takes the
value -1 on at least one residue. These facts realize the function
as a nontrivial Dirichlet character in Mathlib.
-/

namespace CohenLenstraWork.QuadraticRegisteredCharacter

open NumberField ZMod CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.QuadraticIdealCoefficients
open CohenLenstraWork.QuadraticCongruence CohenLenstraWork.QuadraticIntegralCoordinates
open CohenLenstraWork.QuadraticExcessFirstMoment
open scoped NumberField BigOperators

private theorem jacobi_congr {m n s : ℕ} (h : m ≡ n [MOD s]) :
    jacobiSym (m : ℤ) s = jacobiSym (n : ℤ) s := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show m%s=n%s from h)

private theorem product_congr {m n b s : ℕ} (f : ZMod b → ℤ) (h : m ≡ n [MOD b*s]) :
    f m * jacobiSym (m : ℤ) s = f n * jacobiSym (n : ℤ) s := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd (dvd_mul_right b s) h),
    jacobi_congr (Nat.ModEq.of_dvd (dvd_mul_left s b) h)]

theorem registered_periodic (d : ℤ) (hs : Squarefree d) (hd : d < 0) {m n : ℕ}
    (h : m ≡ n [MOD (quadFundDisc d).natAbs]) :
    symbol (quadFundDisc d) m = symbol (quadFundDisc d) n := by
  rcases conductor_cases d hs hd with ⟨s,hs,he⟩|⟨s,hs,he⟩|⟨s,hs,he⟩
  · rw [he,odd_conductor _ _ hs,odd_conductor _ _ hs]
    apply jacobi_congr
    simpa [he] using h
  · rw [he,four_conductor _ _ hs,four_conductor _ _ hs]
    apply product_congr
    simpa [he,Int.natAbs_mul] using h
  · have hm : m ≡ n [MOD 8*s] := by simpa [he,Int.natAbs_mul] using h
    have odd := Nat.odd_iff.mp hs
    rcases (show s%4=1 ∨ s%4=3 by omega) with h1|h3
    · rw [he,eight_conductor_one _ _ h1,eight_conductor_one _ _ h1]
      exact product_congr _ hm
    · rw [he,eight_conductor_three _ _ h3,eight_conductor_three _ _ h3]
      exact product_congr _ hm

theorem symbol_zero_of_not_coprime (D : ℤ) (n : ℕ) (h : ¬n.Coprime D.natAbs) : symbol D n = 0 := by
  obtain ⟨p,hp,hpn,hpD⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let _ : Fact p.Prime := ⟨hp⟩
  have div : (p : ℤ) ∣ D := Int.dvd_natAbs.mp (by exact_mod_cast hpD)
  obtain ⟨t,rfl⟩ := hpn
  rw [symbol_mul,(symbol_zero_iff _ p).mpr div,zero_mul]

theorem negative_value (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    ∃ n : ℕ, symbol (quadFundDisc d) n = -1 := by
  rcases conductor_cases d hs hd with ⟨s,hs,he⟩|⟨s,hs,he⟩|⟨s,hs,he⟩
  · exact ⟨s-1,by rw [he,odd_reflect s 1 hs (by omega),symbol_one]⟩
  · exact ⟨1+2*s,by rw [he,four_half_shift s 1 hs,symbol_one]⟩
  · exact ⟨1+4*s,by rw [he,eight_half_shift s 1 hs,symbol_one]⟩

private theorem val_symbol (d : ℤ) (hs : Squarefree d) (hd : d < 0) (n : ℕ) :
    symbol (quadFundDisc d) (n : ZMod (quadFundDisc d).natAbs).val = symbol (quadFundDisc d) n := by
  apply registered_periodic d hs hd
  rw [ZMod.val_natCast]
  exact Nat.mod_modEq _ _

theorem modulus_ne_zero (d : ℤ) (hd : d < 0) : (quadFundDisc d).natAbs ≠ 0 := by
  have h : quadFundDisc d < 0 := by unfold quadFundDisc; split_ifs <;> omega
  exact Int.natAbs_ne_zero.mpr h.ne

noncomputable def character (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    DirichletCharacter ℂ (quadFundDisc d).natAbs := by
  let q := (quadFundDisc d).natAbs
  let _ : NeZero q := ⟨modulus_ne_zero d hd⟩
  refine { toFun := fun x ↦ (symbol (quadFundDisc d) x.val : ℂ)
           map_one' := ?_, map_mul' := ?_, map_nonunit' := ?_ }
  · simpa [symbol_one] using congrArg (Int.cast (R := ℂ)) (val_symbol d hs hd 1)
  · intro x y
    have h : ((x.val*y.val : ℕ) : ZMod q) = x*y := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    have v := val_symbol d hs hd (x.val*y.val)
    rw [h] at v
    rw [v,symbol_mul,Int.cast_mul]
  · intro x hx
    apply Int.cast_eq_zero.mpr
    apply symbol_zero_of_not_coprime
    intro h
    apply hx
    have hu := (ZMod.isUnit_iff_coprime x.val q).mpr h
    simpa only [ZMod.natCast_zmod_val] using hu

theorem character_nat (d : ℤ) (hs : Squarefree d) (hd : d < 0) (n : ℕ) :
    character d hs hd n = (symbol (quadFundDisc d) n : ℂ) :=
  congrArg (Int.cast (R := ℂ)) (val_symbol d hs hd n)

theorem character_nontrivial (d : ℤ) (hs : Squarefree d) (hd : d < 0) : character d hs hd ≠ 1 := by
  obtain ⟨n,hn⟩ := negative_value d hs hd
  intro eq
  have eval := character_nat d hs hd n
  rw [eq,hn] at eval
  by_cases hu : IsUnit (n : ZMod (quadFundDisc d).natAbs)
  · rw [MulChar.one_apply hu] at eval
    norm_num at eval
  · rw [MulChar.map_nonunit _ hu] at eval
    norm_num at eval

/-- Unconditional value at one for the registered character of each negative squarefree radicand. -/
theorem character_lvalue (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    (character d Fact.out hd).LFunction 1 =
      ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  exact lvalue_of_registered_character d hd _ (character_nontrivial d Fact.out hd)
    (character_nat d Fact.out hd)

theorem character_factorization (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0)
    {s : ℂ} (hs : 1 < s.re) :
    letI : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
    dedekindZeta (K d) s = riemannZeta s * (character d Fact.out hd).LFunction s := by
  let _ : NeZero (quadFundDisc d).natAbs := ⟨modulus_ne_zero d hd⟩
  apply CohenLenstraWork.ImaginaryQuadraticResidue.factorization_of_counts _ _ _ hs
  intro n hn
  simpa [character_nat] using congrArg (Int.cast (R := ℂ)) (field_ideals_divisor_sum d n hn)

end CohenLenstraWork.QuadraticRegisteredCharacter
