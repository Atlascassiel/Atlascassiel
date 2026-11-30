import CohenLenstra.RankTableau
import CohenLenstra.RankTransitionProbability

/-! # The finite path mass is the reciprocal of the automorphism count -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

private theorem real_row_factor (p t r i : ℕ) (hp : 1 < p) (hi : i ≤ r) :
    ((p^(t+r)-p^i*p^t : ℕ) : ℝ) = (p : ℝ)^(t+r)*(1-1/(p : ℝ)^(r-i)) := by
  have le : p^i*p^t ≤ p^(t+r) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have pn : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hp).ne'
  have splitP : (p : ℝ)^r = (p : ℝ)^i*(p : ℝ)^(r-i) := by
    rw [← pow_add,show i+(r-i)=r by omega]
  rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,pow_add,splitP]
  field_simp [pn]

theorem partition_aut_mass (p : ℕ) [Fact p.Prime] {m k : ℕ} (e : Fin m → ℕ)
    (he : Antitone e) (hlt : ∀ i, e i < k) :
    (Nat.card (RowProduct p e ≃* RowProduct p e) : ℝ) =
      (p : ℝ)^(∑ j ∈ Finset.range k, rowRank e j * rowRank e j) *
        ∏ j ∈ Finset.range k, rankEta p (rowRank e j-rowRank e (j+1)) := by
  let h := rowRank e
  let F (n : ℕ) := ∑ t ∈ Finset.range n, h t
  let B := RowProduct p e
  have tors (n : ℕ) : Nat.card (powMonoidHom (p^n) : B →* B).ker = p^(F n) := profile_row_product p e n
  have factor (i : Fin m) :
      ((Nat.card (powMonoidHom ((p^(e i))*p) : B →* B).ker -
        p^(i : ℕ)*Nat.card (powMonoidHom (p^(e i)) : B →* B).ker : ℕ) : ℝ) =
        (p : ℝ)^(F (e i+1)) * (1-1/(p : ℝ)^(h (e i)-(i : ℕ))) := by
    rw [← pow_succ,tors,tors,show F (e i+1) = F (e i)+h (e i) from Finset.sum_range_succ ..]
    exact real_row_factor p _ _ _ (Fact.out : p.Prime).one_lt ((row_at_least_iff e he (e i) i).mp le_rfl).le
  rw [card_ordered_automorphisms p m e he,Nat.cast_prod]
  change (∏ i : Fin m, ((Nat.card (powMonoidHom ((p^(e i))*p) : B →* B).ker -
    p^(i : ℕ)*Nat.card (powMonoidHom (p^(e i)) : B →* B).ker : ℕ) : ℝ)) = _
  simp only [factor,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have cols : (∑ i, F (e i+1)) = ∑ t ∈ Finset.range k, rowRank e t * rowRank e t :=
    partition_column_squares e hlt
  rw [cols]
  exact congrArg (_ * ·) (partition_fiber_product e he hlt (fun n => 1-1/(p : ℝ)^n))

theorem terminated_path_mass (p : ℕ) [Fact p.Prime] {m k : ℕ} (e : Fin m → ℕ)
    (he : Antitone e) (hlt : ∀ i, e i < k) (endRank : rowRank e k = 0) :
    rankInitial p (rowRank e 0) * (∏ j ∈ Finset.range k, rankTransition p (rowRank e j) (rowRank e (j+1))) =
      1 / (Nat.card (RowProduct p e ≃* RowProduct p e) : ℝ) := by
  rw [rank_path_product p (Fact.out : p.Prime).one_lt,Finset.sum_range_succ,endRank,partition_aut_mass p e he hlt]
  simp [rankEta]

end Syxtek.CohenLenstra
