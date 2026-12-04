module

public import QuadraticSplitCyclicity
public import OddTargetRestriction

/-! Bounded split primes generate a subgroup containing every odd-order ideal class. -/

public section

namespace CohenLenstraWork.SplitPrimeGeneration

open scoped nonZeroDivisors NumberField
open NumberField

/-- The two distinct prime ideals of norm l whose product is (l). -/
@[expose] def IsSplitPair {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] (l : ℕ) (P Q : (Ideal R)⁰) : Prop :=
  l.Prime ∧ P≠Q ∧ (P : Ideal R).IsPrime ∧ (Q : Ideal R).IsPrime ∧
  Ideal.absNorm (P : Ideal R)=l ∧ Ideal.absNorm (Q : Ideal R)=l ∧
  (P : Ideal R)*(Q : Ideal R)=Ideal.span {(l : R)}

/-- If a product of two ideals is principal, either ideal class belongs to exactly the same subgroups. -/
theorem mem_iff_partner_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    (H : Subgroup (ClassGroup R)) (P Q : (Ideal R)⁰) {a : R}
    (product : (P : Ideal R)*(Q : Ideal R)=Ideal.span {a}) :
    ClassGroup.mk0 P ∈ H ↔ ClassGroup.mk0 Q ∈ H := by
  have principal : (((P*Q : (Ideal R)⁰) : Ideal R)).IsPrincipal := ⟨⟨a,product⟩⟩
  have pair := (ClassGroup.mk0_eq_one_iff (R:=R) (I:=((P*Q : (Ideal R)⁰) : Ideal R))
    (P*Q).property).mpr principal
  rw [map_mul,mul_comm] at pair
  have inv : ClassGroup.mk0 Q=(ClassGroup.mk0 P)⁻¹ := eq_inv_iff_mul_eq_one.mpr pair
  rw [inv,Subgroup.inv_mem_iff]

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private def idealsWithSquareIn (H : Subgroup (ClassGroup R)) : Submonoid (Ideal R) where
  carrier := {I | ∀ hi : I ∈ (Ideal R)⁰, (ClassGroup.mk0 ⟨I,hi⟩)^2 ∈ H}
  one_mem' := by
    intro _
    change (ClassGroup.mk0 (1 : (Ideal R)⁰))^2 ∈ H
    simp
  mul_mem' := by
    intro I J hI hJ hIJ
    have nz := mem_nonZeroDivisors_iff_ne_zero.mp hIJ
    let X : (Ideal R)⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr (left_ne_zero_of_mul nz)⟩
    let Y : (Ideal R)⁰ := ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr (right_ne_zero_of_mul nz)⟩
    change (ClassGroup.mk0 (X*Y))^2 ∈ H
    rw [map_mul,mul_pow]
    exact H.mul_mem (hI X.property) (hJ Y.property)

/-- In any number field the squares of bounded prime classes generate every class square. -/
theorem class_squares_of_bounded_prime_squares (K : Type*) [Field K] [NumberField K]
    (H : Subgroup (ClassGroup (𝓞 K))) (bounded : ∀ P : (Ideal (𝓞 K))⁰,
      (P : Ideal (𝓞 K)).IsPrime → (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤
        PrimeIdealCyclicity.minkowskiBound K → (ClassGroup.mk0 P)^2 ∈ H)
    (x : ClassGroup (𝓞 K)) : x^2 ∈ H := by
  classical
  obtain ⟨I,hI,small⟩ := NumberField.exists_ideal_in_class_of_norm_le x
  have factor : (I : Ideal (𝓞 K)) ∈ idealsWithSquareIn H := by
    rw [← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
    apply Submonoid.multiset_prod_mem
    intro J hJ
    change ∀ hi : J ∈ (Ideal (𝓞 K))⁰, (ClassGroup.mk0 ⟨J,hi⟩)^2 ∈ H
    intro hi
    have prime := (Ideal.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hJ
    have le := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
      (Ideal.absNorm_dvd_absNorm_of_le prime.2)
    exact bounded ⟨J,hi⟩ prime.1 ((Nat.cast_le.mpr le).trans small)
  change ∀ hi : (I : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰,
    (ClassGroup.mk0 ⟨(I : Ideal (𝓞 K)),hi⟩)^2 ∈ H at factor
  rw [← hI]
  exact factor I.property

/-- One choice from each bounded split pair in degree two suffices to contain every square. -/
theorem squares_mem_of_bounded_split_pairs (K : Type*) [Field K] [NumberField K]
    (rank : Module.finrank ℤ (𝓞 K)=2) (H : Subgroup (ClassGroup (𝓞 K)))
    (covers : ∀ (l : ℕ) (P Q : (Ideal (𝓞 K))⁰),
      (l : ℝ) ≤ PrimeIdealCyclicity.minkowskiBound K → IsSplitPair l P Q →
      ClassGroup.mk0 P ∈ H ∨ ClassGroup.mk0 Q ∈ H)
    (x : ClassGroup (𝓞 K)) : x^2 ∈ H := by
  apply class_squares_of_bounded_prime_squares K H _ x
  intro P prime small
  by_cases trivial : (ClassGroup.mk0 P)^2=1
  · rw [trivial]
    exact H.one_mem
  obtain ⟨l,hl,nP,Q,diff,hQ,nQ,product⟩ :=
    QuadraticSplitCyclicity.split_partner_of_nontrivial_square rank P prime trivial
  have split : IsSplitPair l P Q := ⟨hl,diff.symm,prime,hQ,nP,nQ,product⟩
  rcases covers l P Q (nP ▸ small) split with h | h
  · exact H.pow_mem h 2
  · exact H.pow_mem ((mem_iff_partner_mem H P Q product).mpr h) 2

/-- Every element killed by an odd exponent is a square, including in a nonabelian group. -/
theorem mem_of_odd_power_eq_one {G : Type*} [Group G] (H : Subgroup G)
    (squares : ∀ y : G, y^2 ∈ H) (n : ℕ) (odd : Odd n) (x : G) (killed : x^n=1) : x ∈ H := by
  obtain ⟨m,hm⟩ := odd
  have e : (m+1)*2=n+1 := by omega
  have rep : (x^(m+1))^2=x := by rw [← pow_mul,e,pow_succ,killed,one_mul]
  exact rep ▸ squares (x^(m+1))

/-- Inclusion induces a bijection on every odd-power kernel. -/
def oddPowerKernelEquiv {G : Type*} [Group G] (H : Subgroup G)
    (squares : ∀ y : G, y^2 ∈ H) (n : ℕ) (odd : Odd n) :
    {x : H // x^n=1} ≃ {x : G // x^n=1} where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val,mem_of_odd_power_eq_one H squares n odd x.val x.property⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every odd-power torsion count of a quadratic field can be computed in the chosen subgroup. -/
theorem quadratic_odd_torsion_count (K : Type*) [Field K] [NumberField K]
    (rank : Module.finrank ℤ (𝓞 K)=2) (H : Subgroup (ClassGroup (𝓞 K)))
    (covers : ∀ (l : ℕ) (P Q : (Ideal (𝓞 K))⁰),
      (l : ℝ) ≤ PrimeIdealCyclicity.minkowskiBound K → IsSplitPair l P Q →
      ClassGroup.mk0 P ∈ H ∨ ClassGroup.mk0 Q ∈ H) (n : ℕ) (odd : Odd n) :
    Nat.card {x : H // x^n=1} = Nat.card {x : ClassGroup (𝓞 K) // x^n=1} :=
  Nat.card_congr (oddPowerKernelEquiv H (squares_mem_of_bounded_split_pairs K rank H covers) n odd)

/-- The same split primes preserve surjections to every finite abelian group of odd order. -/
theorem quadratic_odd_surjection_count (K : Type*) [Field K] [NumberField K]
    (rank : Module.finrank ℤ (𝓞 K)=2) (H : Subgroup (ClassGroup (𝓞 K)))
    (covers : ∀ (l : ℕ) (P Q : (Ideal (𝓞 K))⁰),
      (l : ℝ) ≤ PrimeIdealCyclicity.minkowskiBound K → IsSplitPair l P Q →
      ClassGroup.mk0 P ∈ H ∨ ClassGroup.mk0 Q ∈ H)
    (B : Type*) [CommGroup B] [Finite B] (odd : Odd (Nat.card B)) :
    Nat.card {f : ClassGroup (𝓞 K) →* B // Function.Surjective f} =
      Nat.card {f : H →* B // Function.Surjective f} := by
  obtain ⟨m,hm⟩ := odd
  apply OddTargetRestriction.odd_surjection_count H
    (squares_mem_of_bounded_split_pairs K rank H covers) m
  intro z
  rw [← hm]
  exact pow_card_eq_one'

end CohenLenstraWork.SplitPrimeGeneration
