import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A marked element and a bound on a weighted class-number sum give
a cyclic subgroup of bounded index inside a primary group. -/

namespace Syxtek.CohenLenstra.BoundedCyclicIndex

theorem marked_sylow_index {A : Type*} [CommGroup A] [Finite A] {p e c : ℕ}
    [Fact p.Prime] (x : A) (mark : orderOf x = p^e)
    (upper : ¬p^(e+c+1) ∣ Nat.card A) :
    ∃ j ≤ c, ∀ P : Sylow p A, ∃ y : P, (y : A) = x ∧ orderOf y = p^e ∧
      Nat.card P = orderOf y * p^j := by
  have hp : p.Prime := Fact.out
  have hn : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have div : p^e ∣ Nat.card A := mark ▸ orderOf_dvd_natCard x
  have lo := (hp.pow_dvd_iff_le_factorization hn).mp div
  have hi : ¬e+c+1 ≤ (Nat.card A).factorization p :=
    fun h => upper ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  refine ⟨(Nat.card A).factorization p - e, by omega, ?_⟩
  intro P
  let K := (powMonoidHom (p^e) : A →* A).ker
  have hK : IsPGroup p K := by
    intro t
    exact ⟨e, Subtype.ext (show (t : A) ^ (p^e) = 1 from t.property)⟩
  have hx : x ∈ K := by
    change x^(p^e) = 1
    rw [← mark, pow_orderOf_eq_one]
  let y : P := ⟨x, hK.le_sylow_of_normal P hx⟩
  have ord : orderOf y = p^e :=
    (orderOf_injective (P : Subgroup A).subtype Subtype.val_injective y).symm.trans mark
  refine ⟨y, rfl, ord, ?_⟩
  rw [P.card_eq_multiplicity, ord, ← pow_add]
  congr 1
  omega

theorem bounded_index_from_mass {ι : Type*} (s : Finset ι)
    (A : ι → Type*) [∀ i, CommGroup (A i)] [∀ i, Finite (A i)]
    (mark : ∀ i, A i) (weight : ι → ℕ) (p e c : ℕ) [Fact p.Prime]
    (orders : ∀ i ∈ s, orderOf (mark i) = p^e)
    (mass : ¬p^(e+c+1) ∣ ∑ i ∈ s, Nat.card (A i) * weight i) :
    ∃ i ∈ s, ∃ j ≤ c, ∀ P : Sylow p (A i), ∃ y : P, (y : A i) = mark i ∧
      orderOf y = p^e ∧ Nat.card P = orderOf y * p^j := by
  classical
  have witness : ∃ i ∈ s, ¬p^(e+c+1) ∣ Nat.card (A i) := by
    by_contra! h
    exact mass (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (h i hi) _)
  obtain ⟨i, hi, h⟩ := witness
  exact ⟨i, hi, marked_sylow_index (mark i) (orders i hi) h⟩

end Syxtek.CohenLenstra.BoundedCyclicIndex
