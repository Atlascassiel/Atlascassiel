import Mathlib.Tactic

/-! # Recover all cyclic class-group moments from one random border -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

private theorem geometric_tail_step (p : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), p^(n-j)*f j) =
      p*(∑ j ∈ Finset.range n, p^(n-1-j)*f j) + f n := by
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,one_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have bound := Finset.mem_range.mp hj
  rw [show n-j=(n-1-j)+1 by omega,pow_succ]
  ring

/-- Differences of consecutive ordinary cyclic moments are recovered exactly. -/
theorem cyclic_border_increment (p : ℝ) (before after : ℕ → ℝ)
    (forward : ∀ n, p^n*after n =
      before n + (p-1)*(∑ j ∈ Finset.range n, p^(n-1-j)*before j)) (n : ℕ) :
    before (n+1)-before n = p^(n+1)*(after (n+1)-after n) := by
  have lo := forward n
  have hi := forward (n+1)
  simp only [Nat.add_sub_cancel] at hi
  rw [geometric_tail_step,pow_succ] at hi
  rw [pow_succ]
  linear_combination p * lo - hi

/-- The full inverse on cyclic targets uses only the observed lower cyclic moments. -/
theorem cyclic_border_inverse (p : ℝ) (before after : ℕ → ℝ)
    (forward : ∀ n, p^n*after n =
      before n + (p-1)*(∑ j ∈ Finset.range n, p^(n-1-j)*before j)) (n : ℕ) :
    before n = p^n*after n - (p-1)*(∑ j ∈ Finset.range n, p^j*after j) := by
  induction n with
  | zero => simpa using (forward 0).symm
  | succ n ih =>
    have step := cyclic_border_increment p before after forward n
    rw [Finset.sum_range_succ,pow_succ]
    rw [pow_succ] at step
    linear_combination ih + step

end Syxtek.CohenLenstra
