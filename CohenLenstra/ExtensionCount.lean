import CohenLenstra.ExtensionMarks

/-!
# Double counting ordinary quotient maps and their marked pairs

Suppose an indexed list of extensions represents every marked pair in
exactly one entry. Each pair then occurs with multiplicity |Hom(G,E)|
in the total count of ordinary quotient maps. Different entries may
have isomorphic middle groups.
-/

namespace Syxtek.CohenLenstra.ExtensionMarks

open scoped BigOperators

local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

noncomputable local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Fintype (Onto A B) := Fintype.ofFinite _

theorem ordinary_extension_sum {ι A G E : Type*} [Fintype ι]
    [CommGroup A] [Finite A] [CommGroup G] [Finite G] [CommGroup E] [Finite E]
    (H : ι → Type*) [∀ i, CommGroup (H i)] [∀ i, Finite (H i)]
    (q : ∀ i, H i →* G) (hq : ∀ i, Function.Surjective (q i)) (e : ∀ i, (q i).ker ≃* E)
    (cover : ∀ m : Mark A G E, ∃! i, ∃ v : Onto A (H i), ofSurjection (q i) (hq i) (e i) v = m) :
    (∑ i, Nat.card (Onto A (H i))) =
      (∑ f : Onto A G, Nat.card (Onto f.val.ker E)) * Nat.card (G →* E) := by
  classical
  let mark (i : ι) := ofSurjection (A := A) (q i) (hq i) (e i)
  let fiber (i : ι) (m : Mark A G E) := {v : Onto A (H i) // mark i v = m}
  have rows (i : ι) : Nat.card (Onto A (H i)) = ∑ m : Mark A G E, Nat.card (fiber i m) := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (mark i)).symm
  have columns (m : Mark A G E) : (∑ i, Nat.card (fiber i m)) = Nat.card (G →* E) := by
    obtain ⟨i,⟨v,hv⟩,hi⟩ := cover m
    rw [Finset.sum_eq_single i]
    · rw [← hv]
      exact card_fiber (q i) (hq i) (e i) v
    · intro j _ hji
      let : IsEmpty (fiber j m) := ⟨fun w => hji (hi j ⟨w.val,w.property⟩)⟩
      exact Nat.card_of_isEmpty
    · simp
  simp_rw [rows]
  rw [Finset.sum_comm]
  simp_rw [columns]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    show Nat.card (Mark A G E) = ∑ f : Onto A G, Nat.card (Onto f.val.ker E) from Nat.card_sigma]
  simp

end Syxtek.CohenLenstra.ExtensionMarks
