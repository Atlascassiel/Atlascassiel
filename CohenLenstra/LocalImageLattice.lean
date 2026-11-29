import Mathlib.Order.Lattice

/-! # Combining local Kummer images by intersections and sums -/

namespace Syxtek.CohenLenstra

/-- If two of three local conditions are the required subgroup, the sum
of the three pairwise intersections is exactly that subgroup. -/
theorem local_image_of_two_good {α : Type*} [Lattice α] (a b c unramified : α)
    (h : (a = unramified ∧ b = unramified) ∨
         (a = unramified ∧ c = unramified) ∨ (b = unramified ∧ c = unramified)) :
    (a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a) = unramified := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    apply le_antisymm
  all_goals first | solve_by_elim [sup_le,inf_le_left,inf_le_right,le_rfl]
                  | simp [inf_comm]

end Syxtek.CohenLenstra
