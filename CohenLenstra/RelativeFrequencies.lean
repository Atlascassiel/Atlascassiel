import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering absolute frequencies from relative frequencies and a mean

Outside each finite set, suppose the score of an observation is at least a.
If a proposed probability law has mean μ < a, a family with limiting mean
at most μ cannot lose a positive fraction of observations at growing types
while its frequencies on each fixed type are proportional to the law.
-/

namespace Syxtek.CohenLenstra

open Filter
open scoped BigOperators

/-- The inequality behind the argument, for a finite sample of observations.
Here S contains the types retained in the calculation. -/
theorem score_deficit_on_finite_types {ι Ω : Type*} [DecidableEq ι]
    (D : Finset Ω) (S : Finset ι) (kind : Ω → ι) (score : ι → ℝ) (a : ℝ)
    (outside : ∀ x ∈ D, kind x ∉ S → a ≤ score (kind x)) :
    a * D.card - ∑ x ∈ D, score (kind x) ≤
      ∑ g ∈ S, (a - score g) * ((D.filter (fun x => kind x = g)).card : ℝ) := by
  classical
  have keep (x : Ω) (hx : x ∈ D) :
      a - score (kind x) ≤ ∑ g ∈ S, if kind x = g then a - score g else 0 := by
    by_cases h : kind x ∈ S
    · simp [h]
    · simpa [h] using sub_nonpos.mpr (outside x hx h)
  calc
    a * D.card - ∑ x ∈ D, score (kind x) = ∑ x ∈ D, (a - score (kind x)) := by
      rw [Finset.sum_sub_distrib]; simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum keep
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_ite]
      simp [mul_comm, sub_mul]

/-- Sufficient finite-cutoff conditions for the normalization factor to
converge to one. The condition on E only uses an eventual upper bound.
The target law enters through its mass and one integrable score. -/
theorem normalize_relative_frequencies {ι : Type*} (S : ℕ → Finset ι)
    (P : ℕ → ι → ℝ) (w b : ι → ℝ) (s E : ℕ → ℝ) (a μ M : ℝ)
    (gap : μ < a) (bounded : ∀ X, s X ∈ Set.Icc 0 M)
    (mass : Tendsto (fun R => ∑ g ∈ S R, w g) atTop (nhds 1))
    (targetMean : Tendsto (fun R => ∑ g ∈ S R, (a - b g) * w g)
      atTop (nhds (a - μ)))
    (relative : ∀ g, Tendsto (fun X => P X g - s X * w g) atTop (nhds 0))
    (partialMass : ∀ R, ∀ᶠ X in atTop, ∑ g ∈ S R, P X g ≤ 1)
    (partialScore : ∀ R, ∀ᶠ X in atTop, a - E X ≤ ∑ g ∈ S R, (a - b g) * P X g)
    (upperMean : ∀ z, μ < z → ∀ᶠ X in atTop, E X ≤ z) :
    Tendsto s atTop (nhds 1) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨c, _, ms, hms, hc⟩ := isCompact_Icc.tendsto_subseq (fun n => bounded (ns n))
  let idx (n : ℕ) := ns (ms n)
  have hi : Tendsto idx atTop atTop := hns.comp hms.tendsto_atTop
  change Tendsto (fun n => s (idx n)) atTop (nhds c) at hc
  have point (g : ι) : Tendsto (fun n => P (idx n) g) atTop (nhds (c * w g)) := by
    have h := ((relative g).comp hi).add (hc.mul_const (w g))
    simpa [Function.comp_def] using h
  have mlim (R : ℕ) : Tendsto (fun n => ∑ g ∈ S R, P (idx n) g) atTop
      (nhds (c * ∑ g ∈ S R, w g)) := by
    simpa only [Finset.mul_sum] using tendsto_finsetSum (S R) (fun g _ => point g)
  have slim (R : ℕ) : Tendsto (fun n => ∑ g ∈ S R, (a-b g)*P (idx n) g) atTop
      (nhds (c * ∑ g ∈ S R, (a-b g)*w g)) := by
    have hs := tendsto_finsetSum (S R) (fun g _ => (point g).const_mul (a-b g))
    simpa only [Finset.mul_sum, mul_left_comm (a - b _) c] using hs
  have hupper (R : ℕ) : c * ∑ g ∈ S R, w g ≤ 1 :=
    le_of_tendsto_of_tendsto (mlim R) tendsto_const_nhds (hi.eventually (partialMass R))
  have hle : c ≤ 1 := by
    simpa using le_of_tendsto_of_tendsto' (mass.const_mul c) tendsto_const_nhds hupper
  have hlower (R : ℕ) : a-μ ≤ c * ∑ g ∈ S R, (a-b g)*w g := by
    by_contra! h
    obtain ⟨y, hlow, hhigh⟩ := exists_between h
    have hE := hi.eventually (upperMean (a-y) (by linarith))
    have hs := hi.eventually (partialScore R)
    have hcut : y ≤ c * ∑ g ∈ S R, (a-b g)*w g := by
      apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => y) tendsto_const_nhds (slim R)
      filter_upwards [hE, hs] with n he hn
      linarith
    exact hlow.not_ge hcut
  have hgap : a-μ ≤ c*(a-μ) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (targetMean.const_mul c) hlower
  have hc1 : c = 1 := by
    apply le_antisymm hle
    by_contra! h
    have := mul_pos (sub_pos.mpr h) (sub_pos.mpr gap)
    nlinarith
  exact ⟨ms, hc1 ▸ hc⟩

end Syxtek.CohenLenstra
