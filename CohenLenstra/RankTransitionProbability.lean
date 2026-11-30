import Mathlib.Tactic

/-! # Finite Markov path probabilities for successive p-ranks -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def rankEta (p m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1-1/(p : ℝ)^(i+1))
noncomputable def rankInitial (p r : ℕ) : ℝ := 1/((p : ℝ)^(r*r)*(rankEta p r)^2)
noncomputable def rankTransition (p r s : ℕ) : ℝ :=
  (rankEta p r)^2 / ((p : ℝ)^(s*s)*(rankEta p s)^2*rankEta p (r-s))

theorem rank_eta_pos {p : ℕ} (hp : 1 < p) (m : ℕ) : 0 < rankEta p m := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  apply Finset.prod_pos
  intro i _
  have hi : 1 < (p : ℝ)^(i+1) := one_lt_pow₀ hp' (Nat.succ_ne_zero _)
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hi)

theorem rank_path_product (p : ℕ) (hp : 1 < p) (h : ℕ → ℕ) (k : ℕ) :
    rankInitial p (h 0) * (∏ j ∈ Finset.range k, rankTransition p (h j) (h (j+1))) =
      1 / ((p : ℝ)^(∑ j ∈ Finset.range (k+1), h j*h j) * (rankEta p (h k))^2 *
        (∏ j ∈ Finset.range k, rankEta p (h j-h (j+1)))) := by
  have pn : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hp).ne'
  have en (a : ℕ) := (rank_eta_pos hp a).ne'
  have prodne (n : ℕ) : (∏ j ∈ Finset.range n, rankEta p (h j-h (j+1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => en _)
  induction k with
  | zero => simp [rankInitial]
  | succ k ih =>
    rw [Finset.prod_range_succ,← mul_assoc,ih,Finset.prod_range_succ,
      Finset.sum_range_succ (fun j => h j*h j) (k+1),pow_add]
    unfold rankTransition
    field_simp [pn,en,prodne]

end Syxtek.CohenLenstra
