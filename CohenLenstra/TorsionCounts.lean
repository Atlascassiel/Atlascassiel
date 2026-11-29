import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting the two possible shapes at Sylow order p²

Taking the kernel of the p-th power map in the entire finite abelian group
recovers the same count as taking it inside its Sylow subgroup. At valuation
two this count distinguishes the cyclic and noncyclic cases. Consequently a
single conditional torsion moment determines both frequencies at that order.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

lemma torsion_card_sylow {A : Type*} [CommGroup A] (p : ℕ) (P : Sylow p A) :
    Nat.card (powMonoidHom p : A →* A).ker = Nat.card (powMonoidHom p : P →* P).ker := by
  let K := (powMonoidHom p : A →* A).ker
  have hK : IsPGroup p K := by
    intro x
    refine ⟨1, Subtype.ext ?_⟩
    simpa only [pow_one, Subgroup.coe_pow, Subgroup.coe_one] using
      show (x : A) ^ p = 1 from x.property
  have leP : K ≤ (P : Subgroup A) := hK.le_sylow_of_normal P
  have hk : K.subgroupOf (P : Subgroup A) = (powMonoidHom p : P →* P).ker := by
    ext x
    change (x : A) ^ p = 1 ↔ x ^ p = 1
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  calc
    Nat.card K = Nat.card (K.subgroupOf (P : Subgroup A)) :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe leP).toEquiv).symm
    _ = _ := congrArg (fun S : Subgroup P => Nat.card S) hk

lemma torsion_at_valuation_two {A : Type*} [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]
    (P : Sylow p A) (hv : (Nat.card A).factorization p = 2) :
    Nat.card (powMonoidHom p : A →* A).ker = if IsCyclic P then p else p ^ 2 := by
  rw [torsion_card_sylow p P]
  have hcard : Nat.card P = p ^ 2 := P.card_eq_multiplicity.trans (congrArg (p ^ ·) hv)
  split_ifs with h
  · let : IsCyclic P := h
    rw [IsCyclic.card_powMonoidHom_ker, hcard, Nat.gcd_eq_right (dvd_pow_self p (by decide : 2 ≠ 0))]
  · have he := (not_isCyclic_iff_exponent_eq_prime (Fact.out : p.Prime) hcard).mp h
    have hker : (powMonoidHom p : P →* P).ker = ⊤ := by
      apply top_unique
      intro x _
      change x ^ p = 1
      exact (congrArg (fun n : ℕ => x ^ n) he.symm).trans (Monoid.pow_exponent_eq_one x)
    rw [hker, Subgroup.card_top, hcard]

lemma sum_torsion_at_valuation_two {ι : Type*} (D : Finset ι) (p : ℕ) [Fact p.Prime]
    (A : ι → Type*) [∀ i, CommGroup (A i)] [∀ i, Finite (A i)]
    (P : ∀ i, Sylow p (A i)) (hv : ∀ i ∈ D, (Nat.card (A i)).factorization p = 2) :
    ∑ i ∈ D, Nat.card (powMonoidHom p : A i →* A i).ker =
      (D.filter (fun i => IsCyclic (P i))).card * p +
      (D.filter (fun i => ¬ IsCyclic (P i))).card * p ^ 2 := by
  calc
    _ = ∑ i ∈ D, (if IsCyclic (P i) then p else p ^ 2) :=
      Finset.sum_congr rfl fun i hi => torsion_at_valuation_two p (P i) (hv i hi)
    _ = _ := by simp [Finset.sum_ite]

/-- Cauchy's theorem supplies at least p elements in the kernel in a divisible group. -/
lemma prime_le_torsion_of_dvd {A : Type*} [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]
    (h : p ∣ Nat.card A) : p ≤ Nat.card (powMonoidHom p : A →* A).ker := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
  have hker : g ∈ (powMonoidHom p : A →* A).ker := by
    change g ^ p = 1
    exact hg ▸ pow_orderOf_eq_one g
  let z : (powMonoidHom p : A →* A).ker := ⟨g, hker⟩
  have hz : orderOf z = p := (Subgroup.orderOf_coe z).symm.trans hg
  have hd := orderOf_dvd_natCard z
  rw [hz] at hd
  exact Nat.le_of_dvd Nat.card_pos hd

lemma torsion_one_of_not_dvd {A : Type*} [CommGroup A] [Finite A] (p : ℕ) [Fact p.Prime]
    (h : ¬ p ∣ Nat.card A) : Nat.card (powMonoidHom p : A →* A).ker = 1 := by
  have hk : (powMonoidHom p : A →* A).ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (show x ^ p = 1 from hx)
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h1 | hp
    · exact orderOf_eq_one_iff.mp h1
    · exact (h (hp ▸ orderOf_dvd_natCard x)).elim
  rw [hk, Subgroup.card_bot]

/-- Exact first-moment remainder. The summand on the right vanishes at 3-ranks zero and one. -/
lemma three_moment_remainder {ι : Type*} (D : Finset ι) (A : ι → Type*)
    [∀ i, CommGroup (A i)] [∀ i, Finite (A i)] :
    (∑ i ∈ D, Nat.card (powMonoidHom 3 : A i →* A i).ker) +
      2 * (D.filter (fun i => ¬ 3 ∣ Nat.card (A i))).card =
    3 * D.card + ∑ i ∈ D, (Nat.card (powMonoidHom 3 : A i →* A i).ker - 3) := by
  let t (i : ι) := Nat.card (powMonoidHom 3 : A i →* A i).ker
  have pointwise (i : ι) : t i + (if ¬ 3 ∣ Nat.card (A i) then 2 else 0) = 3 + (t i - 3) := by
    by_cases hd : 3 ∣ Nat.card (A i)
    · have ht : 3 ≤ t i := prime_le_torsion_of_dvd 3 hd
      simp only [if_neg (not_not_intro hd)]
      omega
    · have ht : t i = 1 := torsion_one_of_not_dvd 3 hd
      simp [hd, ht]
  have h := Finset.sum_congr (s₁ := D) rfl (fun i _ => pointwise i)
  simpa [Finset.sum_add_distrib, Finset.sum_ite, Nat.mul_comm, t] using h

end Syxtek.CohenLenstra
