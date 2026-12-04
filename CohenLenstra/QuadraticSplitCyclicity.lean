module

public import PrimeIdealCyclicity

/-! A detecting prime in a quadratic number field lies above a split rational prime. -/

public section

namespace CohenLenstraWork.QuadraticSplitCyclicity

open scoped nonZeroDivisors NumberField
open NumberField

theorem two_torsion_killed_by_test {G : Type*} [Group G] (x : G) {p k : ℕ}
    (odd : Odd p) (full : x^(k*p)=1) (sq : x^2=1) : x^k=1 := by
  have ys : (x^k)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,sq,one_pow]
  obtain ⟨i,rfl⟩ := odd
  rw [pow_mul,pow_succ,pow_mul,ys,one_pow,one_mul] at full
  exact full

/-- A prime class not killed by two has a distinct complementary prime above the same rational prime. -/
theorem split_partner_of_nontrivial_square {R : Type*} [CommRing R] [IsDedekindDomain R]
    [CharZero R] [Module.Free ℤ R] [Module.Finite ℤ R] (rank : Module.finrank ℤ R = 2)
    (P : (Ideal R)⁰) (prime : (P : Ideal R).IsPrime) (nontriv : (ClassGroup.mk0 P)^2≠1) :
    ∃ l : ℕ, l.Prime ∧ Ideal.absNorm (P : Ideal R)=l ∧
      ∃ Q : (Ideal R)⁰, Q≠P ∧ (Q : Ideal R).IsPrime ∧ Ideal.absNorm (Q : Ideal R)=l ∧
        (P : Ideal R)*(Q : Ideal R)=Ideal.span {(l : R)} := by
  let : (P : Ideal R).IsMaximal := prime.isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨l,j,hj,hmem,hl,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow (P : Ideal R)
  obtain ⟨V,hV⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have cast_ne : (l : R) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have V0 : V ≠ 0 := by
    intro h
    apply cast_ne
    apply Ideal.span_singleton_eq_bot.mp
    rw [hV,h,mul_zero,Ideal.zero_eq_bot]
  let Q : (Ideal R)⁰ := ⟨V,mem_nonZeroDivisors_iff_ne_zero.mpr V0⟩
  have principal : (((P*Q : (Ideal R)⁰) : Ideal R)).IsPrincipal := ⟨⟨(l : R),hV.symm⟩⟩
  have classEq : ClassGroup.mk0 (P*Q)=1 :=
    (ClassGroup.mk0_eq_one_iff (R:=R) (I:=((P*Q : (Ideal R)⁰) : Ideal R)) (P*Q).property).mpr principal
  rw [map_mul] at classEq
  have normProduct : Ideal.absNorm (P : Ideal R) * Ideal.absNorm V = l^2 := by
    rw [← map_mul,← hV,Ideal.absNorm_span_natCast,rank]
  have nonunit : Ideal.absNorm V ≠ 1 := by
    intro hu
    have Q1 : Q=1 := Subtype.ext ((Ideal.absNorm_eq_one_iff.mp hu).trans Ideal.one_eq_top.symm)
    rw [Q1,map_one,mul_one] at classEq
    exact nontriv (by rw [classEq,one_pow])
  have divides : l^j ∣ l^2 := ⟨Ideal.absNorm V,by simpa only [← hN] using normProduct.symm⟩
  have upper : j ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hl.one_lt).mp divides
  have first : j=1 := by
    by_contra h
    have j2 : j=2 := by omega
    rw [hN,j2] at normProduct
    exact nonunit (Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos 2) (by simpa only [mul_one] using normProduct))
  rw [first,pow_one] at hN
  rw [hN,pow_two] at normProduct
  have normQ := Nat.eq_of_mul_eq_mul_left hl.pos normProduct
  have diff : Q≠P := by
    intro h
    exact nontriv (by simpa only [h,pow_two] using classEq)
  have primeQ : V.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [normQ]; exact hl)
  exact ⟨l,hl,hN,Q,diff,primeQ,normQ,hV.symm⟩

theorem cyclic_sylow_iff_split_prime (K : Type*) [Field K] [NumberField K]
    (rank : Module.finrank ℤ (𝓞 K) = 2) (p r m : ℕ) [Fact p.Prime] (odd : Odd p)
    (size : Nat.card (ClassGroup (𝓞 K)) = p^(r+1)*m) (cop : ¬p ∣ m)
    (S : Sylow p (ClassGroup (𝓞 K))) :
    IsCyclic S ↔ ∃ l : ℕ, l.Prime ∧ (l : ℝ) ≤ PrimeIdealCyclicity.minkowskiBound K ∧
      ∃ P Q : (Ideal (𝓞 K))⁰, P≠Q ∧ (P : Ideal (𝓞 K)).IsPrime ∧ (Q : Ideal (𝓞 K)).IsPrime ∧
        Ideal.absNorm (P : Ideal (𝓞 K))=l ∧ Ideal.absNorm (Q : Ideal (𝓞 K))=l ∧
        (P : Ideal (𝓞 K))*(Q : Ideal (𝓞 K))=Ideal.span {(l : 𝓞 K)} ∧
          (ClassGroup.mk0 P)^(p^r*m)≠1 := by
  rw [PrimeIdealCyclicity.cyclic_sylow_iff_bounded_prime K p r m size cop S]
  constructor
  · rintro ⟨P,prime,small,mark⟩
    have full : (ClassGroup.mk0 P)^((p^r*m)*p)=1 := by
      rw [Nat.mul_right_comm,← pow_succ,← size]
      exact pow_card_eq_one'
    have nontriv := fun h => mark (two_torsion_killed_by_test (ClassGroup.mk0 P) odd full h)
    obtain ⟨l,hl,nP,Q,diff,hQ,nQ,prod⟩ := split_partner_of_nontrivial_square rank P prime nontriv
    exact ⟨l,hl,nP ▸ small,P,Q,Ne.symm diff,prime,hQ,nP,nQ,prod,mark⟩
  · rintro ⟨l,_,small,P,Q,_,prime,_,nP,_,_,mark⟩
    exact ⟨P,prime,nP ▸ small,mark⟩

/-- For a split rational prime, the two choices have inverse ideal classes. -/
theorem either_prime_gives_same_test {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P Q : (Ideal R)⁰) {a : R} (prod : (P : Ideal R)*(Q : Ideal R)=Ideal.span {a}) (n : ℕ) :
    (ClassGroup.mk0 P)^n=1 ↔ (ClassGroup.mk0 Q)^n=1 := by
  have pr : (((P*Q : (Ideal R)⁰) : Ideal R)).IsPrincipal := ⟨⟨a,prod⟩⟩
  have cls : ClassGroup.mk0 (P*Q)=1 :=
    (ClassGroup.mk0_eq_one_iff (R:=R) (I:=((P*Q : (Ideal R)⁰) : Ideal R)) (P*Q).property).mpr pr
  rw [map_mul,mul_comm] at cls
  have inv : ClassGroup.mk0 Q = (ClassGroup.mk0 P)⁻¹ := eq_inv_iff_mul_eq_one.mpr cls
  rw [inv,inv_pow,inv_eq_one]

/-- The integer inequality used by the imaginary quadratic prime search. -/
theorem discriminant_search_window (K : Type*) [Field K] [NumberField K]
    (rank : Module.finrank ℚ K = 2) (places : NumberField.InfinitePlace.nrComplexPlaces K=1)
    {l : ℕ} (small : (l : ℝ) ≤ PrimeIdealCyclicity.minkowskiBound K) :
    9*(l : ℤ)^2 ≤ 4*|discr K| := by
  let q : ℝ := |(discr K : ℝ)|
  have form : PrimeIdealCyclicity.minkowskiBound K = (2 / Real.pi)*Real.sqrt q := by
    unfold PrimeIdealCyclicity.minkowskiBound
    rw [rank,places]
    norm_num [q]
    ring
  rw [form] at small
  have hpi : (l : ℝ)*Real.pi ≤ 2*Real.sqrt q := calc
    _ ≤ ((2 / Real.pi)*Real.sqrt q)*Real.pi := mul_le_mul_of_nonneg_right small Real.pi_pos.le
    _ = _ := by field_simp
  have hs : 3*(l : ℝ) ≤ 2*Real.sqrt q := by
    nlinarith only [hpi,mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) (sub_nonneg.mpr Real.pi_gt_three.le)]
  have squares := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 3*l) hs
  have realBound : 9*(l : ℝ)^2 ≤ 4*q := by
    nlinarith only [squares,Real.sq_sqrt (abs_nonneg (discr K : ℝ))]
  dsimp [q] at realBound
  exact_mod_cast realBound

end CohenLenstraWork.QuadraticSplitCyclicity
