import CohenLenstra.RankWeightNormalization

/-! # Recovering the first-rank law from adjacent balances and tightness -/

namespace Syxtek.CohenLenstra

open Filter
open scoped BigOperators Topology

/-- The finite rank probabilities capture all but an arbitrarily small mass for
all sufficiently large discriminant cutoffs. -/
def RankTight (P : ℕ → ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ,
  ∀ R ≥ R₀, ∀ᶠ X in atTop, |(∑ r ∈ Finset.range R, P r X)-1| < ε

/-- Tightness fixes the normalization that the local adjacent balances leave free. -/
theorem atom_limits_of_adjacent_balance (P : ℕ → ℕ → ℝ) (w a : ℕ → ℝ)
    (model : HasSum w 1) (ratios : ∀ r, w (r+1) = a r * w r)
    (balance : ∀ r, Tendsto (fun X => P (r+1) X - a r * P r X) atTop (𝓝 0))
    (tight : RankTight P) : ∀ r, Tendsto (P r) atTop (𝓝 (w r)) := by
  have w0 : w 0 ≠ 0 := by
    intro h
    have zeros (r : ℕ) : w r = 0 := by
      induction r with
      | zero => exact h
      | succ r ih => rw [ratios r,ih,mul_zero]
    have bad : HasSum (fun _ : ℕ => (0:ℝ)) 1 := by simpa only [funext zeros] using model
    exact one_ne_zero (bad.unique hasSum_zero)
  let scale (X : ℕ) := P 0 X / w 0
  have errors (r : ℕ) : Tendsto (fun X => P r X - scale X*w r) atTop (𝓝 0) := by
    induction r with
    | zero => simp [scale,w0]
    | succ r ih =>
      have h := (balance r).add (ih.const_mul (a r))
      have eq (X : ℕ) : (P (r+1) X-a r*P r X)+a r*(P r X-scale X*w r) =
          P (r+1) X-scale X*w (r+1) := by rw [ratios r]; ring
      simpa only [mul_zero,add_zero,eq] using h
  have finiteErrors (R : ℕ) : Tendsto (fun X =>
      (∑ r ∈ Finset.range R, P r X)-scale X*(∑ r ∈ Finset.range R, w r)) atTop (𝓝 0) := by
    simpa only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range R) (fun r _ => errors r)
  have calibrated : Tendsto scale atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    let δ := min (ε/8) (1/4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have small : δ ≤ ε/8 := min_le_left _ _
    have quarter : δ ≤ 1/4 := min_le_right _ _
    obtain ⟨R₀,hR₀⟩ := tight δ hδ
    obtain ⟨R₁,hR₁⟩ := (Metric.tendsto_atTop.mp model.tendsto_sum_nat) δ hδ
    let R := max R₀ R₁
    let W := ∑ r ∈ Finset.range R, w r
    have wm : |W-1|<δ := by simpa [W,Real.dist_eq] using hR₁ R (le_max_right _ _)
    have hw : 1/2 < W := by linarith [(abs_lt.mp wm).1]
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hR₀ R (le_max_left _ _))
    obtain ⟨N₁,hN₁⟩ := (Metric.tendsto_atTop.mp (finiteErrors R)) δ hδ
    refine ⟨max N₀ N₁,fun X hX => ?_⟩
    have hm := hN₀ X ((le_max_left _ _).trans hX)
    have hd := hN₁ X ((le_max_right _ _).trans hX)
    rw [Real.dist_eq,sub_zero] at hd
    change |(∑ r ∈ Finset.range R, P r X)-scale X*W| < δ at hd
    have err : |(scale X-1)*W| < 3*δ := by
      rw [abs_lt]
      constructor <;> linarith [(abs_lt.mp hd).1,(abs_lt.mp hd).2,(abs_lt.mp hm).1,
        (abs_lt.mp hm).2,(abs_lt.mp wm).1,(abs_lt.mp wm).2]
    rw [abs_mul,abs_of_pos (lt_trans (by norm_num) hw)] at err
    rw [Real.dist_eq]
    nlinarith [mul_nonneg (abs_nonneg (scale X-1)) (show 0 ≤ W-1/2 by linarith)]
  intro r
  have h := (errors r).add (calibrated.mul_const (w r))
  simpa using h

/-- The initial rank weights have a ratio with no infinite product. -/
theorem first_rank_adjacent_ratio (p : ℕ) [Fact p.Prime] (r : ℕ) :
    firstRankWeight p (r+1) = (p:ℝ)/((p:ℝ)^(r+1)-1)^2 * firstRankWeight p r := by
  let E := ∏ i ∈ Finset.range r, (1-1/(p:ℝ)^(i+1))
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pp : 0 < (p:ℝ) := lt_trans zero_lt_one hp
  have high (i : ℕ) : 1 < (p:ℝ)^(i+1) := one_lt_pow₀ hp (by omega)
  have diff (i : ℕ) : 0 < 1-1/(p:ℝ)^(i+1) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (high i))
  have en : E ≠ 0 := (Finset.prod_pos (fun i _ => diff i)).ne'
  have hn : (p:ℝ)^(r+1)-1 ≠ 0 := sub_ne_zero.mpr (high r).ne'
  have powers : (p:ℝ)^((r+1)*(r+1)) * p = (p:ℝ)^(r*r)*((p:ℝ)^(r+1))^2 := by
    rw [←pow_succ,←pow_mul,←pow_add]
    congr 1
    ring
  have step : (∏ i ∈ Finset.range (r+1), (1-1/(p:ℝ)^(i+1))) =
    E*(1-1/(p:ℝ)^(r+1)) := Finset.prod_range_succ _ r
  unfold firstRankWeight
  dsimp only
  rw [step]
  change _ = _ * (_ * (1 / ((p:ℝ)^(r*r)*E^2)))
  field_simp [en,hn,(diff r).ne',pp.ne',pow_ne_zero _ pp.ne']
  linear_combination (CohenLenstraHeuristics.cohenLenstraWeight p 0 Unit) * powers

/-- Each rank limit also supplies the adjacent balances and the required tightness. -/
theorem adjacent_balance_characterization (P : ℕ → ℕ → ℝ) (w a : ℕ → ℝ)
    (model : HasSum w 1) (ratios : ∀ r, w (r+1) = a r * w r) :
    (∀ r, Tendsto (P r) atTop (𝓝 (w r))) ↔
      (∀ r, Tendsto (fun X => P (r+1) X - a r * P r X) atTop (𝓝 0)) ∧ RankTight P := by
  constructor
  · intro limits
    constructor
    · intro r
      simpa only [←ratios r,sub_self] using (limits (r+1)).sub ((limits r).const_mul (a r))
    · intro ε he
      have half : 0 < ε/2 := by linarith
      obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp model.tendsto_sum_nat (ε/2) half
      refine ⟨n,fun R hR => ?_⟩
      have wm := hn R hR
      have finite := tendsto_finsetSum (Finset.range R) (fun i _ => limits i)
      obtain ⟨X₀,hX₀⟩ := Metric.tendsto_atTop.mp finite (ε/2) half
      filter_upwards [eventually_ge_atTop X₀] with X hx
      have near := hX₀ X hx
      rw [Real.dist_eq] at wm near
      rw [abs_lt] at wm near ⊢
      constructor <;> linarith [wm.1,wm.2,near.1,near.2]
  · rintro ⟨balances,tight⟩
    exact atom_limits_of_adjacent_balance P w a model ratios balances tight

/-- The two field-statistical assertions are equivalent to the exact R3 first-rank step. -/
theorem exact_rank_law_iff_adjacent :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H1 ↔
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r,
        Tendsto (fun X => firstRankFrequency p (r+1) X -
          (p:ℝ)/((p:ℝ)^(r+1)-1)^2 * firstRankFrequency p r X) atTop (𝓝 0)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → RankTight (firstRankFrequency p)) := by
  have per (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :=
    adjacent_balance_characterization (firstRankFrequency p) (firstRankWeight p)
      (fun r => (p:ℝ)/((p:ℝ)^(r+1)-1)^2) (first_rank_weight_total_and_mean p hp).1
      (first_rank_adjacent_ratio p)
  constructor
  · intro h
    exact ⟨fun p _ hp => ((per p hp).mp (h p hp)).1,
      fun p _ hp => ((per p hp).mp (h p hp)).2⟩
  · rintro ⟨balances,tight⟩ p _ hp
    exact (per p hp).mpr ⟨balances p hp,tight p hp⟩

end Syxtek.CohenLenstra
