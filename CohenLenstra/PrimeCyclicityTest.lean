module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-! A nontrivial Sylow subgroup is cyclic precisely when a generating class survives h/p. -/

public section

namespace CohenLenstraWork.PrimeCyclicityTest

theorem cyclic_sylow_iff_witness {A : Type*} [CommGroup A] [Finite A]
    (p r m : ℕ) [Fact p.Prime] (size : Nat.card A = p^(r+1)*m) (cop : ¬p ∣ m)
    (P : Sylow p A) : IsCyclic P ↔ ∃ x : A, x^(p^r*m) ≠ 1 := by
  have hp := (Fact.out : p.Prime)
  have m0 : m ≠ 0 := fun h => cop (h ▸ dvd_zero p)
  have sizeP : Nat.card P = p^(r+1) := by
    rw [P.card_eq_multiplicity,size,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0]
    simp [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd cop]
  constructor
  · intro cy
    obtain ⟨y,hy⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cy
    refine ⟨(y : A),?_⟩
    intro killed
    have divides := orderOf_dvd_of_pow_eq_one killed
    have ord : orderOf (y : A) = p^(r+1) :=
      (orderOf_injective (P : Subgroup A).subtype Subtype.val_injective y).trans (hy.trans sizeP)
    rw [ord,pow_succ] at divides
    exact cop (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos r) divides)
  · rintro ⟨x,hx⟩
    let y := x^m
    have high : y^(p^(r+1)) = 1 := by
      change (x^m)^(p^(r+1))=1
      rw [← pow_mul,Nat.mul_comm,← size]
      exact pow_card_eq_one'
    have low : y^(p^r) ≠ 1 := by simpa [y,← pow_mul,Nat.mul_comm] using hx
    obtain ⟨j,hj,hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one high)
    have level : j = r+1 := by
      by_contra h
      exact low (orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow p (by omega : j ≤ r)))
    let K := (powMonoidHom (p^(r+1)) : A →* A).ker
    have hK : IsPGroup p K := fun z => ⟨r+1,Subtype.ext (show (z : A)^(p^(r+1))=1 from z.property)⟩
    let z : P := ⟨y,hK.le_sylow_of_normal P (show y ∈ K from high)⟩
    have same : orderOf z = orderOf y :=
      (orderOf_injective (P : Subgroup A).subtype Subtype.val_injective z).symm
    exact isCyclic_of_orderOf_eq_card z (by rw [same,hord,level,sizeP])

theorem generating_witness_iff {A : Type*} [CommGroup A] (S : Set A)
    (generate : Subgroup.closure S = ⊤) (n : ℕ) :
    (∃ x : A, x^n≠1) ↔ ∃ x ∈ S, x^n≠1 := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra! all
    let K := (powMonoidHom n : A →* A).ker
    have le : Subgroup.closure S ≤ K := (Subgroup.closure_le K).mpr (by
      intro y hy
      exact all y hy)
    rw [generate] at le
    exact hx (le (show x ∈ (⊤ : Subgroup A) from trivial))
  · rintro ⟨x,_,h⟩
    exact ⟨x,h⟩

theorem cyclic_sylow_iff_generating_witness {A : Type*} [CommGroup A] [Finite A]
    (p r m : ℕ) [Fact p.Prime] (size : Nat.card A = p^(r+1)*m) (cop : ¬p ∣ m)
    (P : Sylow p A) (S : Set A) (generate : Subgroup.closure S = ⊤) :
    IsCyclic P ↔ ∃ x ∈ S, x^(p^r*m)≠1 :=
  (cyclic_sylow_iff_witness p r m size cop P).trans (generating_witness_iff S generate _)

end CohenLenstraWork.PrimeCyclicityTest
