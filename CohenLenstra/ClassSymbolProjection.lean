import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

/-! Finite projections for joint cubic-character readings whose sum is fixed. -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

/-- Summing over the missing residue runs once through all possible totals. -/
theorem class_symbol_shift_sum {A B : Type*} [Fintype A] [AddGroup A]
    [AddCommMonoid B] (s : A) (w : A → B) :
    ∑ t : A, w (t+s) = ∑ e : A, w e :=
  Equiv.sum_comp (Equiv.addRight s) w

/-- If the joint weight depends only on the sum, integrating out any one
coordinate leaves a constant, independent of all the other coordinates. -/
theorem class_symbol_uniform_projection {A B ι : Type*} [Fintype A] [AddCommGroup A]
    [Fintype ι] [DecidableEq ι] [AddCommMonoid B] (i : ι) (x : ι → A) (w : A → B) :
    ∑ t : A, w (∑ j : ι, Function.update x i t j) = ∑ e : A, w e := by
  have expand (t : A) :
      ∑ j : ι, Function.update x i t j = t + ∑ j ∈ Finset.univ.erase i, x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  simp_rw [expand]
  exact class_symbol_shift_sum _ w

/-- Taking absolute differences and integrating the whole joint table
multiplies the distance of the total weights by the number of free masks. -/
theorem class_symbol_joint_distance {A M : Type*} [Fintype A] [AddGroup A] [Fintype M]
    (total : M → A) (w v : A → ℝ) :
    ∑ z : M, ∑ t : A, |w (t+total z) - v (t+total z)| =
      (Fintype.card M : ℝ) * ∑ e : A, |w e - v e| := by
  have shift (z : M) :
      ∑ t : A, |w (t+total z) - v (t+total z)| = ∑ e : A, |w e-v e| :=
    class_symbol_shift_sum (total z) (fun e => |w e-v e|)
  simp_rw [shift]
  simp

end Syxtek.CohenLenstra
