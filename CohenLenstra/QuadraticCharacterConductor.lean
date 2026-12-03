import QuadraticCharacterParity

/-!
# The registered character has its full conductor

For each prime p dividing q, we construct a residue congruent to one
modulo q/p on which the character is -1. At an odd prime the Chinese
remainder theorem isolates a nonsquare modulo p. At two the witness
is the half-period shift of one.
-/

namespace CohenLenstraWork.QuadraticCharacterConductor

open NumberField ZMod CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.QuadraticIdealCoefficients
open CohenLenstraWork.QuadraticRegisteredCharacter CohenLenstraWork.QuadraticExcessFirstMoment
open CohenLenstraWork.QuadraticCongruence

private theorem nonsquare_digit (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a : ℕ, jacobiSym (a : ℤ) p = -1 := by
  obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨x.val,?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  change quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) = -1
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hx

private theorem odd_witness (b s p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hb : ¬p ∣ b) (div : p ∣ b*s) (sq : ¬p^2 ∣ b*s) :
    ∃ n : ℕ, n ≡ 1 [MOD b*s/p] ∧ (n : ZMod b) = 1 ∧ jacobiSym (n : ℤ) s = -1 := by
  have prime := (Fact.out : p.Prime)
  obtain ⟨r,rfl⟩ := (prime.dvd_mul.mp div).resolve_left hb
  have rearrange : b*(p*r) = p*(b*r) := by ring
  have nd : ¬p ∣ b*r := by
    rintro ⟨c,hc⟩
    exact sq ⟨c,by rw [rearrange,hc]; ring⟩
  have rn : r ≠ 0 := by rintro rfl; simp at sq
  obtain ⟨t,ht⟩ := nonsquare_digit p hp
  let n := Nat.chineseRemainder (prime.coprime_iff_not_dvd.mpr nd) t 1
  have sr := Nat.ModEq.of_dvd (dvd_mul_left r b) n.property.2
  have sb := Nat.ModEq.of_dvd (dvd_mul_right b r) n.property.2
  refine ⟨n.val,?_,by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr sb,?_⟩
  · simpa only [rearrange,Nat.mul_div_cancel_left _ prime.pos] using n.property.2
  · rw [jacobiSym.mul_right' _ prime.ne_zero rn,jacobi_congr n.property.1,ht,jacobi_congr sr]
    simp

private theorem odd_model (D : ℤ) (b s p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hb : ¬p ∣ b)
    (modulus : D.natAbs=b*s) (div : p ∣ D.natAbs) (sq : ¬p^2 ∣ D.natAbs)
    (model : ∀ n : ℕ, (n : ZMod b)=1 → symbol D n = jacobiSym (n : ℤ) s) :
    ∃ n : ℕ, n ≡ 1 [MOD D.natAbs/p] ∧ symbol D n = -1 := by
  rw [modulus] at div sq ⊢
  obtain ⟨n,hq,hb,hs⟩ := odd_witness b s p hp hb div sq
  exact ⟨n,hq,(model n hb).trans hs⟩

theorem prime_conductor_witness (d : ℤ) (hs : Squarefree d) (hd : d < 0)
    (p : ℕ) [Fact p.Prime] (div : p ∣ (quadFundDisc d).natAbs) :
    ∃ n : ℕ, n ≡ 1 [MOD (quadFundDisc d).natAbs/p] ∧ symbol (quadFundDisc d) n = -1 := by
  have prime := (Fact.out : p.Prime)
  by_cases hp : p=2
  · subst p
    rcases conductor_cases d hs hd with ⟨s,h,he⟩|⟨s,h,he⟩|⟨s,h,he⟩
    · simp [he] at div
      omega
    · rw [he]
      norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
      refine ⟨1+2*s,?_,by rw [four_half_shift _ _ h,symbol_one]⟩
      change (1+2*s) % (4*s/2) = 1 % (4*s/2)
      rw [show 4*s/2=2*s by omega,Nat.add_mod_right]
    · rw [he]
      norm_num only [Int.natAbs_mul,Int.natAbs_natCast]
      refine ⟨1+4*s,?_,by rw [eight_half_shift _ _ h,symbol_one]⟩
      change (1+4*s) % (8*s/2) = 1 % (8*s/2)
      rw [show 8*s/2=4*s by omega,Nat.add_mod_right]
  · have sq : ¬p^2 ∣ (quadFundDisc d).natAbs := by
      intro h
      apply no_odd_prime_square d hs p hp
      apply Int.dvd_natAbs.mp
      exact_mod_cast h
    have nd2 : ¬p ∣ 2 := fun h ↦ ((Nat.dvd_prime Nat.prime_two).mp h).elim prime.ne_one hp
    rcases conductor_cases d hs hd with ⟨s,h,he⟩|⟨s,h,he⟩|⟨s,h,he⟩
    · apply odd_model _ 1 s p hp (by simpa using prime.ne_one) (by simp [he]) div sq
      intro n _
      rw [he,odd_conductor _ _ h]
    · apply odd_model _ 4 s p hp (fun dvd ↦ nd2 (prime.dvd_of_dvd_pow (n := 2) dvd))
        (by norm_num [he,Int.natAbs_mul]) div sq
      intro n hn
      rw [he,four_conductor _ _ h,hn,map_one,one_mul]
    · apply odd_model _ 8 s p hp (fun dvd ↦ nd2 (prime.dvd_of_dvd_pow (n := 3) dvd))
        (by norm_num [he,Int.natAbs_mul]) div sq
      intro n hn
      have oh := Nat.odd_iff.mp h
      rcases (show s%4=1 ∨ s%4=3 by omega) with h1|h3
      · rw [he,eight_conductor_one _ _ h1,hn,map_one,one_mul]
      · rw [he,eight_conductor_three _ _ h3,hn,map_one,one_mul]

theorem character_primitive (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (character d hs hd).IsPrimitive := by
  let q := (quadFundDisc d).natAbs
  let χ := character d hs hd
  change χ.conductor=q
  by_contra neq
  obtain ⟨t,ht⟩ := χ.conductor_dvd_level
  change q=χ.conductor*t at ht
  have tne : t ≠ 1 := fun h ↦ neq (by simpa [h] using ht.symm)
  obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd tne
  let _ : Fact p.Prime := ⟨hp⟩
  have factor : q = (χ.conductor*m)*p := ht.trans (by rw [hm]; ring)
  have dvd : p ∣ q := ⟨χ.conductor*m,factor.trans (mul_comm _ _)⟩
  have cd : χ.conductor ∣ q/p := ⟨m,by rw [factor,Nat.mul_div_cancel _ hp.pos]⟩
  obtain ⟨n,hn,hnχ⟩ := prime_conductor_witness d hs hd p dvd
  have ne : χ (n : ZMod q) = -1 := by rw [character_nat,hnχ]; norm_num
  have cop : IsCoprime (n : ℤ) (q : ℤ) := by
    apply (χ.apply_ne_zero_iff _).mp
    simpa only [Int.cast_natCast,ne,ne_eq] using (show (-1 : ℂ) ≠ 0 by norm_num)
  have same : (n : ZMod χ.conductor) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd cd hn)
  have val := χ.primitiveCharacter_apply_of_isCoprime cop
  rw [Int.cast_natCast,Int.cast_natCast,same,map_one,ne] at val
  norm_num at val

end CohenLenstraWork.QuadraticCharacterConductor
