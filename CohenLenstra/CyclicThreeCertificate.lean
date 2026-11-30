import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Extracting an exact cyclic Sylow group from a count of odd traces -/

namespace Syxtek.CohenLenstra

/-- A cube of an odd-norm quadratic integer has even trace. -/
theorem cubic_trace_even (s n : ℤ) (hn : Odd n) : Even (s^3 - 3*n*s) := by
  rcases hn with ⟨w, hw⟩
  rcases Int.even_or_odd s with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨4*u^3-3*n*u, ?_⟩
    rw [hu]
    ring
  · refine ⟨(2*u+1)*(2*u^2+2*u-3*w-1), ?_⟩
    rw [hu,hw]
    ring

theorem odd_trace_mass_valuation (q e W : ℕ) (hq : q % 9 = 2 ∨ q % 9 = 5)
    (count : 3 * W = q ^ (3 ^ e) + 1) : padicValNat 3 W = e := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have div : 3 ∣ q+1 := by omega
  have unit : ¬3 ∣ q := by omega
  have h1 : padicValNat 3 (q+1) = 1 := by
    have lo := one_le_padicValNat_of_dvd (p := 3) (by omega : q+1 ≠ 0) div
    have no : ¬3^2 ∣ q+1 := by norm_num; omega
    have hi : ¬2 ≤ padicValNat 3 (q+1) := fun h =>
      no ((padicValNat_dvd_iff_le (by omega : q+1 ≠ 0)).2 h)
    omega
  have odd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have lte := padicValNat.pow_add_pow odd3 div unit (odd3.pow (n := e))
  have pos : W ≠ 0 := by intro z; rw [z, mul_zero] at count; omega
  rw [one_pow, ← count, padicValNat.mul (by decide) pos, padicValNat_self,
    padicValNat.prime_pow, h1] at lte
  omega

theorem cyclic_sylow_from_mark {A : Type*} [CommGroup A] [Finite A]
    (p e : ℕ) [Fact p.Prime] (a : A) (mark : orderOf a = p^e)
    (upper : ¬p^(e+1) ∣ Nat.card A) (P : Sylow p A) :
    Nat.card P = p^e ∧ IsCyclic P := by
  have hp : p.Prime := Fact.out
  have nonzero : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have lower : p^e ∣ Nat.card A := mark ▸ orderOf_dvd_natCard a
  have ord : (Nat.card A).factorization p = e := by
    have lo := (hp.pow_dvd_iff_le_factorization nonzero).1 lower
    have hi : ¬ e+1 ≤ (Nat.card A).factorization p :=
      fun h => upper ((hp.pow_dvd_iff_le_factorization nonzero).2 h)
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) lo
  have sizeP : Nat.card P = p^e := P.card_eq_multiplicity.trans (congrArg (p ^ ·) ord)
  let K := (powMonoidHom (p^e) : A →* A).ker
  have hK : IsPGroup p K := by
    intro x
    exact ⟨e, Subtype.ext (show (x : A) ^ (p^e) = 1 from x.property)⟩
  have ha : a ∈ K := by
    change a ^ (p^e) = 1
    rw [← mark, pow_orderOf_eq_one]
  let y : P := ⟨a, hK.le_sylow_of_normal P ha⟩
  have horder : orderOf y = orderOf a := (orderOf_injective
    (P : Subgroup A).subtype Subtype.val_injective y).symm
  exact ⟨sizeP, isCyclic_of_orderOf_eq_card y (horder.trans (mark.trans sizeP.symm))⟩

/-- A sum of class numbers with integer weights can certify a whole cyclic Sylow group. -/
theorem cyclic_sylow_of_weighted_mass {ι : Type*} (s : Finset ι)
    (A : ι → Type*) [∀ i, CommGroup (A i)] [∀ i, Finite (A i)]
    (a : ∀ i, A i) (w : ι → ℕ) (p e : ℕ) [Fact p.Prime]
    (mark : ∀ i ∈ s, orderOf (a i) = p^e)
    (mass : ¬p^(e+1) ∣ ∑ i ∈ s, Nat.card (A i) * w i) :
    ∃ i ∈ s, ∀ P : Sylow p (A i), Nat.card P = p^e ∧ IsCyclic P := by
  classical
  have witness : ∃ i ∈ s, ¬p^(e+1) ∣ Nat.card (A i) := by
    by_contra! h
    exact mass (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (h i hi) _)
  obtain ⟨i, hi, upper⟩ := witness
  exact ⟨i, hi, cyclic_sylow_from_mark p e (a i) (mark i hi) upper⟩

theorem cyclic_three_sylow_of_odd_trace_sum {ι : Type*} (s : Finset ι)
    (A : ι → Type*) [∀ i, CommGroup (A i)] [∀ i, Finite (A i)]
    (a : ∀ i, A i) (w : ι → ℕ) (q e : ℕ) (hq : q % 9 = 2 ∨ q % 9 = 5)
    (mark : ∀ i ∈ s, orderOf (a i) = 3^e)
    (count : 3 * (∑ i ∈ s, Nat.card (A i) * w i) = q ^ (3 ^ e) + 1) :
    ∃ i ∈ s, ∀ P : Sylow 3 (A i), Nat.card P = 3^e ∧ IsCyclic P := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let W := ∑ i ∈ s, Nat.card (A i) * w i
  have nonzero : W ≠ 0 := by
    have eq : 3 * W = q ^ (3 ^ e) + 1 := count
    intro z
    rw [z, mul_zero] at eq
    omega
  have ord := odd_trace_mass_valuation q e W hq count
  apply cyclic_sylow_of_weighted_mass s A a w 3 e mark
  intro allDvd
  have tooLarge := (padicValNat_dvd_iff_le nonzero).1 allDvd
  omega

end Syxtek.CohenLenstra
