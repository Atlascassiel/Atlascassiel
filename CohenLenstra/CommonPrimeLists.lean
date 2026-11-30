import Mathlib.Tactic

/-! # A single list of primes that detects every member of a finite family -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

noncomputable def missedPrimeLists {P : Type*} [Fintype P] (m : ℕ) (bad : Finset P) :
    Finset (Fin m → P) := by
  classical
  exact Finset.univ.filter fun f => ∀ i, f i ∈ bad

theorem missedPrimeLists_card {P : Type*} [Fintype P] (m : ℕ) (bad : Finset P) :
    (missedPrimeLists m bad).card = bad.card ^ m := by
  classical
  let e : ↥(missedPrimeLists m bad) ≃ (Fin m → ↥bad) := {
    toFun := fun f i => ⟨f.1 i, (Finset.mem_filter.mp f.2).2 i⟩
    invFun := fun f => ⟨fun i => (f i).1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i => (f i).2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

/-- Each witness excludes the lists made entirely of its missed primes.
If their total count is smaller than the number of lists, one list hits
every witness at least once. The same prime may be sampled twice. -/
theorem exists_common_prime_list {P W : Type*} [Fintype P] (m : ℕ)
    (s : Finset W) (bad : W → Finset P)
    (h : (∑ w ∈ s, (bad w).card ^ m) < Fintype.card P ^ m) :
    ∃ f : Fin m → P, ∀ w ∈ s, ∃ i, f i ∉ bad w := by
  classical
  let lists := s.biUnion fun w => missedPrimeLists m (bad w)
  have hc : lists.card < Fintype.card (Fin m → P) := calc
    lists.card ≤ ∑ w ∈ s, (missedPrimeLists m (bad w)).card := Finset.card_biUnion_le
    _ = ∑ w ∈ s, (bad w).card ^ m := by simp only [missedPrimeLists_card]
    _ < Fintype.card (Fin m → P) := by simpa using h
  obtain ⟨f,hf⟩ : ∃ f, f ∉ lists := by
    by_contra! hold
    have heq := Finset.eq_univ_of_forall hold
    simp [heq] at hc
  refine ⟨f,fun w hw => ?_⟩
  by_contra! miss
  apply hf
  exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, miss⟩⟩

end Syxtek.CohenLenstra
