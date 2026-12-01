import Mathlib.Tactic

/-! Finite reflection identities for the trivial Sylow group and the unknown
second elementary quotient moment. Syxtek (@Atlascassiel), with Codex. -/

namespace Syxtek.CohenLenstra.ScholzMomentBalances

/-- m and n count imaginary and real mirror cubics. The correction term
comes only from nontrivial equal-rank fields. -/
theorem nontrivial_jump_balance (m n : ℕ) (j : Prop) [Decidable j]
    (mirror : m = if j then 3*n+1 else n) :
    (3 : ℤ)*(if j then 1 else 0)-2*(if m=0 then 0 else 1) =
      (m : ℤ)-3*(n : ℤ)+(if j ∨ m=0 then 0 else 2*((n : ℤ)-1)) := by
  by_cases hj : j
  · simp only [hj,if_true] at mirror
    simp [hj,mirror]
  · simp only [hj,if_false] at mirror
    subst m
    by_cases hn : n=0
    · simp [hj,hn]
    · simp [hj,hn]
      omega

theorem two_thirds_lower (m n : ℕ) (j : Prop) [Decidable j]
    (mirror : m = if j then 3*n+1 else n) :
    (m : ℤ)-3*(n : ℤ) ≤ 3*(if j then 1 else 0)-2*(if m=0 then 0 else 1) := by
  rw [nontrivial_jump_balance m n j mirror]
  by_cases h : j ∨ m=0
  · simp [h]
  · have hj : ¬j := fun x => h (Or.inl x)
    have hm : m ≠ 0 := fun x => h (Or.inr x)
    simp only [hj,if_false] at mirror
    rw [if_neg h]
    omega

/-- The elementary two-generator count splits into its real mirror
count and two nonnegative marked corrections on a rank jump. -/
theorem second_moment_jump (u : ℤ) (j : Prop) [Decidable j] :
    let t := if j then 3*u else u
    (t-1)*(t-3) = (u-1)*(u-3) +
      8*(if j then (u-1)*(u-3) else 0) + 24*(if j then u-1 else 0) := by
  by_cases h : j
  · simp [h]
    ring
  · simp [h]

/-- A local cell can have unpaired jumps only to the extent allowed by
the two cubic counts and the total number of fields. -/
theorem unmatched_jumps (J Z M P N : ℝ) (upper : J ≤ M-P) (lower : N-M ≤ Z) :
    max 0 (J-Z) ≤ max 0 (2*M-P-N) := max_le_max_left _ (by linarith)

end Syxtek.CohenLenstra.ScholzMomentBalances
