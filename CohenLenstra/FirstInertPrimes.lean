import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Syxtek.CohenLenstra.FirstInertPrimes

/-- Ordered pairs of different quotient fields meeting the same prime, after adding a pivot. -/
private theorem add_collision_block {p L E : ℤ}
    (h : (p + 1) * E = (p - 1) * L * (L - 1)) :
    (p + 1) * (E + ((p - 1)*L+1) * (((p - 1)*L+1)-1)) =
      (p - 1) * (L+((p - 1)*L+1)) * (L+((p - 1)*L+1)-1) := by
  linear_combination h

theorem pivot_power (p : ℤ) (r : ℕ) :
    p^r = (p - 1) * (∑ i ∈ Finset.range r, p^i) + 1 := by
  linear_combination -(geom_sum_mul p r)

theorem first_prime_collisions (p : ℤ) (r : ℕ) :
    (p + 1) * (∑ i ∈ Finset.range r, p^i * (p^i - 1)) =
      (p - 1) * (∑ i ∈ Finset.range r, p^i) * ((∑ i ∈ Finset.range r, p^i) - 1) := by
  induction r with
  | zero => simp
  | succ r ih => simpa only [Finset.sum_range_succ, ← pivot_power p r] using (add_collision_block ih)

/-- A detecting linear form has one representative with value one on the new basis vector. -/
def normalizedPivot (A : Type*) [One A] (k : ℕ) :
    {f : Fin (k+1) → A // f 0 = 1} ≃ (Fin k → A) where
  toFun f i := f.val i.succ
  invFun v := ⟨Fin.cons 1 v, rfl⟩
  left_inv f := Subtype.ext (funext (Fin.cases f.property.symm (fun _ => rfl)))
  right_inv _ := rfl

theorem normalized_pivot_card (p k : ℕ) [NeZero p] :
    Fintype.card {f : Fin (k+1) → ZMod p // f 0 = 1} = p^k := by
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    Fintype.card_congr (normalizedPivot (ZMod p) k)

theorem secondary_gap_identity (t : ℝ) :
    (1+t)*(1+t^2) + t^3*(1+t)^2 - (1+t^3)^2 =
      t + (t^2 + 2*t^4 + t^5*(1-t)) := by
  ring

theorem secondary_gap_pos {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (1+t^3)^2 < (1+t)*(1+t^2) + t^3*(1+t)^2 :=
  sub_pos.mp ((secondary_gap_identity t).symm ▸
    add_pos_of_pos_of_nonneg ht
      (add_nonneg (add_nonneg (sq_nonneg t) (mul_nonneg (le_of_lt zero_lt_two) (pow_nonneg ht.le 4)))
        (mul_nonneg (pow_nonneg ht.le 5) (sub_nonneg.mpr hu))))

/-- Truncating a descending family of prime sets at y preserves all its levels
as soon as the first set is contained in the cutoff. -/
theorem all_lift_levels_captured {ι α : Type*} (base : Set α) (level : ι → Set α)
    (cutoff : Set α) (nested : ∀ j, level j ⊆ base) (covered : base ⊆ cutoff) (j : ι) :
    level j ∩ cutoff = level j :=
  Set.inter_eq_left.mpr ((nested j).trans covered)

end Syxtek.CohenLenstra.FirstInertPrimes
