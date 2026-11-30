import CohenLenstra.RankTransitions
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Recovering the exact first-rank law from sparse scalar tests -/

namespace Syxtek.CohenLenstra

open Filter CohenLenstraHeuristics
open scoped BigOperators Topology Classical NumberField

/-- Uniformly bounded coefficients converge individually if and only if their
power series tend to zero at every point of one positive sequence tending to zero. -/
theorem sparse_series_detects_atoms (a : ℕ → ℕ → ℝ) (C : ℝ)
    (ha : ∀ r X, |a r X| ≤ C) (z : ℕ → ℝ)
    (hz : ∀ k, 0 < z k ∧ z k ≤ 1/2) (hzlim : Tendsto z atTop (𝓝 0)) :
    (∀ r, Tendsto (a r) atTop (𝓝 0)) ↔
      ∀ k, Tendsto (fun X => ∑' j, a j X * (z k)^j) atTop (𝓝 0) := by
  let row (n k X j : ℕ) := a (n+j) X * (z k)^j
  let tailSum (n k X : ℕ) := ∑' j, row n k X j
  let bound (j : ℕ) := C * (1/2 : ℝ)^j
  have hC : 0 ≤ C := (abs_nonneg _).trans (ha 0 0)
  have major : Summable bound :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
  have rowBound (n k X j : ℕ) : ‖row n k X j‖ ≤ bound j := by
    rw [Real.norm_eq_abs, show row n k X j = a (n+j) X * (z k)^j from rfl, abs_mul,
      abs_of_nonneg (pow_nonneg (hz k).1.le _)]
    exact mul_le_mul (ha _ _) (pow_le_pow_left₀ (hz k).1.le (hz k).2 _) (pow_nonneg (hz k).1.le j) hC
  have summ (n k X : ℕ) : Summable (row n k X) := major.of_norm_bounded (rowBound n k X)
  have bounded (n k X : ℕ) : |tailSum n k X| ≤ 2*C := by
    have sn := (summ n k X).norm
    calc
      |tailSum n k X| ≤ ∑' j, ‖row n k X j‖ := norm_tsum_le_tsum_norm sn
      _ ≤ ∑' j, bound j := sn.tsum_le_tsum (rowBound n k X) major
      _ = 2*C := by
        simp only [bound, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1/2:ℝ) < 1)]
        ring
  have recur (n k X : ℕ) : tailSum n k X = a n X + z k * tailSum (n+1) k X := by
    rw [show tailSum n k X = row n k X 0 + ∑' j, row n k X (j+1) from
       (summ n k X).tsum_eq_zero_add]
    simp only [row, Nat.add_zero, pow_zero, mul_one, tailSum, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro j
    rw [show n+(j+1) = n+1+j by omega, pow_succ]
    ring
  constructor
  · intro points k
    have vanishes (j : ℕ) : Tendsto (fun X => row 0 k X j) atTop (𝓝 0) := by
      simpa [row] using (points j).mul_const ((z k)^j)
    have result := tendsto_tsum_of_dominated_convergence major vanishes
      (Eventually.of_forall (fun X j => rowBound 0 k X j))
    simpa [row] using result
  · intro tests
    have extract (n : ℕ) (limits : ∀ k, Tendsto (tailSum n k) atTop (𝓝 0)) :
        Tendsto (a n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have scale : Tendsto (fun k => z k * (2*C)) atTop (𝓝 0) := by
        simpa using hzlim.mul_const (2*C)
      obtain ⟨k, hk⟩ := (scale.eventually_lt_const (by linarith : (0:ℝ) < ε/2)).exists
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (limits k)) (ε/2) (by linarith)
      refine ⟨N, fun X hX => ?_⟩
      have small := hN X hX
      rw [Real.dist_eq, sub_zero] at small ⊢
      have eq : a n X = tailSum n k X - z k * tailSum (n+1) k X := by
        linarith [recur n k X]
      calc
        |a n X| = |tailSum n k X - z k * tailSum (n+1) k X| := congrArg abs eq
        _ ≤ |tailSum n k X| + |z k * tailSum (n+1) k X| := abs_sub _ _
        _ = |tailSum n k X| + z k * |tailSum (n+1) k X| := by
          rw [abs_mul, abs_of_pos (hz k).1]
        _ ≤ |tailSum n k X| + z k * (2*C) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (bounded _ _ _) (hz k).1.le) _
        _ < ε := by linarith
    have allTails (n : ℕ) : ∀ k, Tendsto (tailSum n k) atTop (𝓝 0) := by
      induction n with
      | zero => simpa [tailSum,row] using tests
      | succ n ih =>
        have atom := extract n ih
        intro k
        have diff := ((ih k).sub atom).div_const (z k)
        have eq (X : ℕ) : (tailSum n k X - a n X) / z k = tailSum (n+1) k X := by
          apply (div_eq_iff (hz k).1.ne').2
          linarith [recur n k X, mul_comm (z k) (tailSum (n+1) k X)]
        simpa only [sub_self, zero_div, eq] using diff
    exact fun n => extract n (allTails n)

noncomputable def firstRankFrequency (p r X : ℕ) : ℝ :=
  let B (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (powMonoidHom p : A →* A).ker = p^r
  (((imagQuadRadicandsUpTo X).filter B).card : ℝ) / (imagQuadRadicandsUpTo X).card

noncomputable def firstRankWeight (p r : ℕ) : ℝ :=
  let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p:ℝ)^(i+1))
  cohenLenstraWeight p 0 Unit * (1 / ((p:ℝ)^(r*r) * (η r)^2))

private theorem firstRankWeight_abs_le (p r : ℕ) (hp : 3 ≤ p) :
    |firstRankWeight p r| ≤ |cohenLenstraWeight p 0 Unit| := by
  let η := ∏ i ∈ Finset.range r, (1 - 1 / (p:ℝ)^(i+1))
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1:ℝ) ≤ p := by linarith
  have factors (i : ℕ) : (2/3:ℝ) ≤ 1 - 1 / (p:ℝ)^(i+1) := by
    have h := pow_le_pow_right₀ hp1 (show 1 ≤ i+1 by omega)
    rw [pow_one] at h
    have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) (hp'.trans h)
    linarith
  have prodBound : (2/3:ℝ)^r ≤ η := by
    calc
      _ = ∏ _i ∈ Finset.range r, (2/3:ℝ) := by rw [Finset.prod_const,Finset.card_range]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => factors i)
  have rle : r ≤ r*r := by nlinarith [Nat.le_mul_self r]
  have den : 1 ≤ (p:ℝ)^(r*r) * η^2 := by
    calc
      (1:ℝ) ≤ ((p:ℝ) * (2/3:ℝ)^2)^r := one_le_pow₀ (by nlinarith)
      _ = (p:ℝ)^r * ((2/3:ℝ)^r)^2 := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 r]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hp1 rle)
        (pow_le_pow_left₀ (by positivity) prodBound 2) (by positivity) (by positivity)
  have invle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) den
  change |cohenLenstraWeight p 0 Unit * (1 / ((p:ℝ)^(r*r) * η^2))| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((p:ℝ)^(r*r) * η^2))]
  exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using invle)

/-- The discrepancy of one bounded test of the first p-rank on the exact field sample. -/
noncomputable def firstRankTest (p : ℕ) (z : ℝ) (X : ℕ) : ℝ :=
  ∑' r, (firstRankFrequency p r X - firstRankWeight p r) * z^r

/-- This is an equivalence with H1 in the submitted third reduction. The unresolved
direction is arithmetic verification of the individual test limits. -/
theorem initial_rank_iff_sparse_tests (z : ℕ → ℝ)
    (hz : ∀ k, 0 < z k ∧ z k ≤ 1/2) (hzlim : Tendsto z atTop (𝓝 0)) :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H1 ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ k,
        Tendsto (firstRankTest p (z k)) atTop (𝓝 0) := by
  have fixed (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
      (∀ r, Tendsto (firstRankFrequency p r) atTop (𝓝 (firstRankWeight p r))) ↔
        ∀ k, Tendsto (firstRankTest p (z k)) atTop (𝓝 0) := by
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    have bound (r X : ℕ) : |firstRankFrequency p r X - firstRankWeight p r| ≤
        1 + |cohenLenstraWeight p 0 Unit| := by
      have hfreq : |firstRankFrequency p r X| ≤ 1 := by
        unfold firstRankFrequency
        dsimp only
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      exact (abs_sub _ _).trans (add_le_add hfreq (firstRankWeight_abs_le p r hp3))
    apply Iff.trans _ (sparse_series_detects_atoms _ _ bound z hz hzlim)
    constructor
    · intro h r
      simpa using (h r).sub_const (firstRankWeight p r)
    · intro h r
      simpa using (h r).add_const (firstRankWeight p r)
  constructor
  · intro h p _ hp
    exact (fixed p hp).mp (h p hp)
  · intro h p _ hp
    exact (fixed p hp).mpr (h p hp)

end Syxtek.CohenLenstra
