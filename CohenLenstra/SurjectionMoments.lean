import CohenLenstra.KernelSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Which arithmetic averages enter the finite sieve?

Expanding the kernel weight in products (t-1)(t-p)... separates its
coefficients from the group-dependent counts.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def momentFactor (p k : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, (t - (p : ℝ)^i)

noncomputable def momentDenominator (p k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((p : ℝ)^(i+1) - 1)

lemma momentDenominator_pos (p k : ℕ) [Fact p.Prime] : 0 < momentDenominator p k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact Finset.prod_pos fun i _ => sub_pos.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero i))

lemma kernelWeight_increment (p k : ℕ) [Fact p.Prime] (t : ℝ) :
    kernelWeight p (k+1) t = kernelWeight p k t +
      ((-1 : ℝ)^(k+1) / momentDenominator p (k+1)) * momentFactor p (k+1) t := by
  let a := ∏ i ∈ Finset.range k, (t - (p : ℝ)^(i+1))
  let b := (p : ℝ)^(k+1)
  have hd := (momentDenominator_pos p k).ne'
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : b - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero k)).ne'
  have hden : momentDenominator p (k+1) = momentDenominator p k * (b-1) :=
    Finset.prod_range_succ _ k
  have hfactor : momentFactor p (k+1) t = a * (t-1) := by
    rw [momentFactor, Finset.prod_range_succ']
    simp [a]
  have h0 : kernelWeight p k t = (-1 : ℝ)^k * (a / momentDenominator p k) := by
    simp only [kernelWeight, Finset.prod_div_distrib, momentDenominator, a]
  have h1 : kernelWeight p (k+1) t = -kernelWeight p k t * ((t-b)/(b-1)) := by
    rw [kernelWeight, kernelWeight, Finset.prod_range_succ, pow_succ (-1 : ℝ)]
    dsimp [b]
    ring
  rw [h1, h0, hden, hfactor, pow_succ (-1 : ℝ)]
  field_simp [hd, hb]
  ring

lemma kernelWeight_expansion (p m : ℕ) [Fact p.Prime] (t : ℝ) :
    kernelWeight p m t = ∑ k ∈ Finset.range (m+1),
      ((-1 : ℝ)^k / momentDenominator p k) * momentFactor p k t := by
  induction m with
  | zero => simp [kernelWeight, momentDenominator, momentFactor]
  | succ m ih =>
    rw [Finset.sum_range_succ, kernelWeight_increment, ih]

/-- Applies to all surjections in a finite sample by taking S as their index set.
Regrouping puts a single group-dependent quantity in each degree. -/
lemma sum_kernelWeight_expansion {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (p m : ℕ) [Fact p.Prime] :
    ∑ i ∈ S, kernelWeight p m (t i) = ∑ k ∈ Finset.range (m+1),
      ((-1 : ℝ)^k / momentDenominator p k) * ∑ i ∈ S, momentFactor p k (t i) := by
  simp_rw [kernelWeight_expansion]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

open Filter

/-- At any fixed degree, finitely many arithmetic moments suffice. The
normalization N counts fields even when the index set S counts maps. -/
lemma tendsto_kernelWeight_average {ι : ℕ → Type*} (S : ∀ X, Finset (ι X))
    (t : ∀ X, ι X → ℝ) (N : ℕ → ℝ) (p m : ℕ) [Fact p.Prime]
    (hm : ∀ k ≤ m, Tendsto (fun X => (∑ i ∈ S X, momentFactor p k (t X i)) / N X)
      atTop (nhds 1)) :
    Tendsto (fun X => (∑ i ∈ S X, kernelWeight p m (t X i)) / N X) atTop
      (nhds (∑ k ∈ Finset.range (m+1), (-1 : ℝ)^k / momentDenominator p k)) := by
  let c (k : ℕ) := (-1 : ℝ)^k / momentDenominator p k
  have H := tendsto_finsetSum (Finset.range (m+1)) (fun k hk =>
    (hm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).const_mul (c k))
  simpa [sum_kernelWeight_expansion, div_eq_mul_inv, Finset.sum_mul, mul_assoc, c] using H

/-- The double limit needs arithmetic moments one degree at a time.
The last hypothesis is an explicit scalar series, independent of the fields. -/
theorem limit_of_marked_moments {ι : ℕ → Type*} (S : ∀ X, Finset (ι X))
    (t : ∀ X, ι X → ℝ) (N f : ℕ → ℝ) (p : ℕ) [Fact p.Prime] (w : ℝ)
    (bounds : ∀ m X, (∑ i ∈ S X, kernelWeight p (2*m+1) (t X i)) / N X ≤ f X ∧
      f X ≤ (∑ i ∈ S X, kernelWeight p (2*m) (t X i)) / N X)
    (moments : ∀ k, Tendsto (fun X => (∑ i ∈ S X, momentFactor p k (t X i)) / N X)
      atTop (nhds 1))
    (series : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1),
      (-1 : ℝ)^k / momentDenominator p k) atTop (nhds w)) :
    Tendsto f atTop (nhds w) := by
  have h m := tendsto_kernelWeight_average S t N p m (fun k _ => moments k)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.1 series).1 a ha)
    have hlo := (tendsto_order.1 (h (2*m+1))).1 a (hm (2*m+1) (by omega))
    exact hlo.mono (fun X hX => hX.trans_le (bounds m X).1)
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.1 series).2 b hb)
    have hhi := (tendsto_order.1 (h (2*m))).2 b (hm (2*m) (by omega))
    exact hhi.mono (fun X hX => (bounds m X).2.trans_lt hX)

end Syxtek.CohenLenstra
