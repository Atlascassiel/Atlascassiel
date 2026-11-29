import CohenLenstra.SurjectionMoments
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The scalar limit in the surjection-moment criterion

For odd p the alternating coefficient series is absolutely convergent.
Its generating function F satisfies F(z)=(1-z/p)F(z/p).
Iteration identifies its value at one with the Cohen–Lenstra product.
-/

namespace Syxtek.CohenLenstra

open Filter
open scoped BigOperators

private noncomputable def coeff (p k : ℕ) : ℝ := (-1 : ℝ)^k / momentDenominator p k

private lemma coeff_zero (p : ℕ) : coeff p 0 = 1 := by simp [coeff, momentDenominator]

private lemma coeff_recur (p k : ℕ) [Fact p.Prime] :
    coeff p (k+1) * (p : ℝ)^(k+1) = coeff p (k+1) - coeff p k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hk : (p : ℝ)^(k+1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero k)).ne'
  have hd := (momentDenominator_pos p k).ne'
  have hstep : momentDenominator p (k+1) =
      momentDenominator p k * ((p : ℝ)^(k+1)-1) := Finset.prod_range_succ _ k
  simp only [coeff, hstep, pow_succ (-1 : ℝ)]
  field_simp [hd, hk]
  ring

private lemma coeff_bound (p k : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ‖coeff p k‖ ≤ (1/2 : ℝ)^k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hden : (2 : ℝ)^k ≤ momentDenominator p k := by
    calc
      (2 : ℝ)^k = ∏ _i ∈ Finset.range k, (2 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun i _ => by norm_num)
        intro i _
        have h := pow_le_pow_right₀ hp.le (show 1 ≤ i+1 by omega)
        rw [pow_one] at h
        linarith
  calc
    ‖coeff p k‖ = 1 / momentDenominator p k := by
      simp [coeff, Real.norm_eq_abs, abs_of_pos (momentDenominator_pos p k)]
    _ ≤ 1 / (2 : ℝ)^k := one_div_le_one_div_of_le (by positivity) hden
    _ = _ := by rw [div_pow, one_pow]

/-- Euler's product identity in the normalization needed for every odd prime. -/
theorem alternating_mass_limit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1),
      (-1 : ℝ)^k / momentDenominator p k) atTop
      (nhds (∏' j : ℕ, (1 - ((p : ℝ)⁻¹)^(j+1)))) := by
  let q := (p : ℝ)⁻¹
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hp
  let row (n k : ℕ) := coeff p k * (q^n)^k
  let F (n : ℕ) := ∑' k, row n k
  have geom : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have bound (n k : ℕ) : ‖row n k‖ ≤ (1/2 : ℝ)^k := by
    have hpow := pow_le_one₀ (pow_nonneg hq0 n) (pow_le_one₀ hq0 hq1.le) (n := k)
    calc
      ‖row n k‖ = ‖coeff p k‖ * (q^n)^k := by
        simp [row, norm_mul, Real.norm_eq_abs, abs_of_nonneg hq0]
      _ ≤ ‖coeff p k‖ := mul_le_of_le_one_right (norm_nonneg _) hpow
      _ ≤ _ := coeff_bound p k hp3
  have summ (n : ℕ) : Summable (row n) := geom.of_norm_bounded (bound n)
  have Fto : Tendsto F atTop (nhds 1) := by
    have pt (k : ℕ) : Tendsto (fun n => row n k) atTop (nhds (if k=0 then 1 else 0)) := by
      cases k with
      | zero => simp [row, coeff_zero]
      | succ k =>
        have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).pow (k+1)).const_mul (coeff p (k+1))
        simpa [row] using z
    have h := tendsto_tsum_of_dominated_convergence geom pt (Eventually.of_forall bound)
    simpa [F] using h
  have recF (n : ℕ) : F n = (1 - q^(n+1)) * F (n+1) := by
    let x := q^(n+1)
    have hx : q^n = (p : ℝ)*x := by
      dsimp [x, q]
      rw [pow_succ]
      have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
      field_simp [hp0]
    have pair (k : ℕ) : row n (k+1) + x * row (n+1) k = row (n+1) (k+1) := by
      change coeff p (k+1) * (q^n)^(k+1) + x * (coeff p k * x^k) =
        coeff p (k+1) * x^(k+1)
      rw [hx, mul_pow]
      calc
        _ = (coeff p (k+1) * (p:ℝ)^(k+1) + coeff p k) * x^(k+1) := by ring
        _ = _ := by rw [coeff_recur]; ring
    have shift (n : ℕ) := (summable_nat_add_iff 1).2 (summ n)
    have sumPair : (∑' k, row n (k+1)) + x * F (n+1) = ∑' k, row (n+1) (k+1) := by
      rw [show x * F (n+1) = ∑' k, x * row (n+1) k by rw [tsum_mul_left]]
      rw [← (shift n).tsum_add ((summ (n+1)).mul_left x)]
      exact tsum_congr pair
    have hn : F n = 1 + ∑' k, row n (k+1) := by
      simpa [F, row, coeff_zero] using (summ n).tsum_eq_zero_add
    have hn' : F (n+1) = 1 + ∑' k, row (n+1) (k+1) := by
      simpa [F, row, coeff_zero] using (summ (n+1)).tsum_eq_zero_add
    change F n = (1-x) * F (n+1)
    linarith
  have iter (n : ℕ) : (∏ j ∈ Finset.range n, (1 - q^(j+1))) * F n = F 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, ← recF, ih]
  have mq : Multipliable (fun j : ℕ => 1 - q^(j+1)) := by
    have hs := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0 hq1)
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  have hv := mq.hasProd.tendsto_prod_nat.mul Fto
  have hprod : (∏' j : ℕ, (1-q^(j+1))) = F 0 := by
    have hlim : Tendsto (fun _ : ℕ => F 0) atTop (nhds (∏' j : ℕ, (1-q^(j+1)))) := by
      simpa only [iter, mul_one] using hv
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  change Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1), coeff p k) atTop
    (nhds (∏' j : ℕ, (1-q^(j+1))))
  rw [hprod]
  have h := (summ 0).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa [F, row, Function.comp_def] using h

end Syxtek.CohenLenstra
