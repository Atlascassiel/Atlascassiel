module

public import PrimeCyclicityTest
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! A cyclic Sylow subgroup is detected by a single prime ideal below Minkowski's bound. -/

public section

namespace CohenLenstraWork.PrimeIdealCyclicity

open scoped nonZeroDivisors NumberField Real
open NumberField NumberField.InfinitePlace

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

set_option maxHeartbeats 1200000 in
private def powerKernelIdeals (n : ℕ) : Submonoid (Ideal R) where
  carrier := {I | ∀ h : I ∈ (Ideal R)⁰, (ClassGroup.mk0 ⟨I,h⟩)^n=1}
  one_mem' := by
    intro _
    change (ClassGroup.mk0 (1 : (Ideal R)⁰))^n=1
    rw [map_one,one_pow]
  mul_mem' := by
    intro I J hI hJ hIJ
    have nz : I*J ≠ (0 : Ideal R) := mem_nonZeroDivisors_iff_ne_zero.mp hIJ
    have ni : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (left_ne_zero_of_mul nz)
    have nj : J ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (right_ne_zero_of_mul nz)
    let X : (Ideal R)⁰ := ⟨I,ni⟩
    let Y : (Ideal R)⁰ := ⟨J,nj⟩
    have hx : (ClassGroup.mk0 X)^n=1 := hI ni
    have hy : (ClassGroup.mk0 Y)^n=1 := hJ nj
    change (ClassGroup.mk0 (X*Y))^n=1
    rw [map_mul,mul_pow,hx,hy,one_mul]

/-- Factor any detecting ideal to find a detecting prime of at most its norm. -/
theorem prime_witness_of_ideal [Module.Free ℤ R] [Module.Finite ℤ R]
    (I : (Ideal R)⁰) (n : ℕ) (survives : (ClassGroup.mk0 I)^n≠1) :
    ∃ J : (Ideal R)⁰, (J : Ideal R).IsPrime ∧
      Ideal.absNorm (J : Ideal R) ≤ Ideal.absNorm (I : Ideal R) ∧ (ClassGroup.mk0 J)^n≠1 := by
  classical
  by_contra! all
  let S : Submonoid (Ideal R) := powerKernelIdeals n
  have hmem : (I : Ideal R) ∈ S := by
    rw [← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
    apply Submonoid.multiset_prod_mem
    intro J hJ
    change ∀ h : J ∈ (Ideal R)⁰, (ClassGroup.mk0 ⟨J,h⟩)^n=1
    intro hnon
    have prime := (Ideal.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hJ
    have le := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
      (Ideal.absNorm_dvd_absNorm_of_le prime.2)
    exact all ⟨J,hnon⟩ prime.1 le
  change ∀ h : (I : Ideal R) ∈ (Ideal R)⁰, (ClassGroup.mk0 ⟨(I : Ideal R),h⟩)^n=1 at hmem
  exact survives (hmem I.property)

@[expose] noncomputable def minkowskiBound (K : Type*) [Field K] [NumberField K] : ℝ :=
  (4 / Real.pi)^nrComplexPlaces K *
    ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K)^(Module.finrank ℚ K) *
      Real.sqrt |discr K|)

/-- The finite prime-ideal test is exact for every number field and every power. -/
theorem class_witness_iff_bounded_prime (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (∃ x : ClassGroup (𝓞 K), x^n≠1) ↔
      ∃ J : (Ideal (𝓞 K))⁰, (J : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ≤ minkowskiBound K ∧ (ClassGroup.mk0 J)^n≠1 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨I,hI,small⟩ := NumberField.exists_ideal_in_class_of_norm_le x
    obtain ⟨J,prime,le,detect⟩ := prime_witness_of_ideal I n (by rwa [hI])
    exact ⟨J,prime,(Nat.cast_le.mpr le).trans small,detect⟩
  · rintro ⟨J,_,_,h⟩
    exact ⟨ClassGroup.mk0 J,h⟩

theorem cyclic_sylow_iff_bounded_prime (K : Type*) [Field K] [NumberField K]
    (p r m : ℕ) [Fact p.Prime] (size : Nat.card (ClassGroup (𝓞 K)) = p^(r+1)*m) (cop : ¬p ∣ m)
    (P : Sylow p (ClassGroup (𝓞 K))) :
    IsCyclic P ↔ ∃ J : (Ideal (𝓞 K))⁰, (J : Ideal (𝓞 K)).IsPrime ∧
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ≤ minkowskiBound K ∧
        (ClassGroup.mk0 J)^(p^r*m)≠1 :=
  (PrimeCyclicityTest.cyclic_sylow_iff_witness p r m size cop P).trans
    (class_witness_iff_bounded_prime K _)

end CohenLenstraWork.PrimeIdealCyclicity
