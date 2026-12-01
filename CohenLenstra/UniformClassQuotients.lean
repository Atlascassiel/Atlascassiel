import CohenLenstra.IndexedLatticeFlags
import Mathlib

/-! Surjection counts after quotienting by any fixed number of uniform marks.
Syxtek (@Atlascassiel), with Codex. -/

namespace Syxtek.CohenLenstra.UniformClassQuotients

open IndexedLatticeFlags
open scoped BigOperators

def markedSubgroup {A : Type*} [Group A] {t : ℕ} (x : Fin t → A) : Subgroup A :=
  Subgroup.closure (Set.range x)

/-- Choose the marked tuple before or after the surjection. -/
def marked_epimorphisms (A H : Type*) [CommGroup A] [Group H] (t : ℕ) :
    (Σ x : Fin t → A, Epi (A ⧸ markedSubgroup x) H) ≃
    (Σ f : Epi A H, Fin t → f.val.ker) := by
  let swap : (Σ x : Fin t → A, {f : Epi A H // markedSubgroup x ≤ f.val.ker}) ≃
      (Σ f : Epi A H, Fin t → f.val.ker) :=
    { toFun := fun ⟨x,f⟩ => ⟨f.val, fun i => ⟨x i, f.property (Subgroup.subset_closure ⟨i, rfl⟩)⟩⟩
      invFun := fun ⟨f,y⟩ => ⟨fun i => (y i).val, f, by
        rw [markedSubgroup, Subgroup.closure_le]
        rintro a ⟨i, rfl⟩
        exact (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaCongrRight fun x : Fin t → A => descend (B := H) (markedSubgroup x)).trans swap

local instance finiteHom {A H : Type*} [Group A] [Group H] [Finite A] [Finite H] :
    Finite (A →* H) :=
  Finite.of_injective (fun f : A →* H => (f : A → H)) DFunLike.coe_injective

/-- Averaging over the actual tuples scales every labelled surjection moment
by the reciprocal of the t-th power of the target order. The integer form
also covers no marks and a target admitting no surjection. -/
theorem uniform_quotient_count (A H : Type*) [CommGroup A] [Fintype A]
    [Group H] [Fintype H] (t : ℕ) :
    (Nat.card H)^t * (∑ x : Fin t → A, Nat.card (Epi (A ⧸ markedSubgroup x) H)) =
    (Nat.card A)^t * Nat.card (Epi A H) := by
  classical
  let : Fintype (Epi A H) := Fintype.ofFinite _
  have counts :
      (∑ x : Fin t → A, Nat.card (Epi (A ⧸ markedSubgroup x) H)) =
      ∑ f : Epi A H, (Nat.card f.val.ker)^t := by
    calc
      _ = Nat.card (Σ x : Fin t → A, Epi (A ⧸ markedSubgroup x) H) := Nat.card_sigma.symm
      _ = Nat.card (Σ f : Epi A H, Fin t → f.val.ker) := Nat.card_congr (marked_epimorphisms A H t)
      _ = _ := by simp
  rw [counts, Finset.mul_sum]
  calc
    _ = ∑ _f : Epi A H, (Nat.card A)^t := by
      apply Finset.sum_congr rfl
      intro f _
      have index : f.val.ker.index = Nat.card H :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f.val f.property).toEquiv
      rw [← Nat.mul_pow, ← index, Subgroup.index_mul_card]
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- The first-layer comparison with the arithmetic cubic sample is a
positive multiple of the adjacent-rank balance. Here q = 3^(r+1). -/
theorem cubic_rank_balance (q a b : ℝ) (hq : 1 < q) :
    (q-1)*b - ((3/q)*a+(1-1/q)*b) =
      (q-1)^2/q * (b-3/(q-1)^2*a) := by
  have h0 : q ≠ 0 := by linarith
  have h1 : q-1 ≠ 0 := by linarith
  field_simp
  ring

end Syxtek.CohenLenstra.UniformClassQuotients
