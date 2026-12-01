import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! The power test on generators and a pair of exact quadratic norm equations. -/

namespace Syxtek.CohenLenstra.ValuationTwoPrimeOrders

theorem norm_witness_3896 :
    (245 : ℕ)^2 + 974 * 22^2 = 3^12 ∧ 245 % 3 ≠ 0 := by
  decide

def lowerSquareRoot (y : Fin 24) : ℕ :=
  [729,728,726,722,718,711,704,694,684,671,657,641,
   623,603,581,555,527,495,459,417,368,308,229,90].getD y.val 0

theorem positive_y_remainders_3956 :
    ∀ y : Fin 24, y.val ≠ 0 →
      (lowerSquareRoot y)^2 < 3^12 - 989 * y.val^2 ∧
      3^12 - 989 * y.val^2 < (lowerSquareRoot y+1)^2 := by
  decide

private theorem no_square_between (x l r : ℕ) (lb : l^2 < r) (ub : r < (l+1)^2) :
    x^2 ≠ r :=
  fun eq => (le_or_gt x l).elim
    (fun hx => (not_le_of_gt lb) (eq.symm.trans_le (Nat.pow_le_pow_left hx 2)))
    (fun hx => (not_le_of_gt ub) ((Nat.pow_le_pow_left hx 2).trans_eq eq))

theorem excluded_norm_3956 (x : ℕ) (y : Fin 24) (hy : y.val ≠ 0) :
    x^2 + 989 * y.val^2 ≠ 3^12 := by
  exact fun h => no_square_between x (lowerSquareRoot y) _
    (positive_y_remainders_3956 y hy).1 (positive_y_remainders_3956 y hy).2
    (Nat.eq_sub_of_add_eq h)

theorem killed_on_closure_iff {A : Type*} [CommGroup A] (s : Set A) (k : ℕ) :
    (∀ g ∈ Subgroup.closure s, g^k = 1) ↔ ∀ g ∈ s, g^k = 1 := by
  exact Subgroup.closure_le (K := (powMonoidHom k : A →* A).ker)

end Syxtek.CohenLenstra.ValuationTwoPrimeOrders
