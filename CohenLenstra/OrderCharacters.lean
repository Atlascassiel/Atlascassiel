import CohenLenstra.OrderAndShape

/-! # Primitive additive-character tests for the class-number valuation -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

noncomputable def valuationTail (m : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.range k, m j

/-- The normalized Ramanujan sum at modulus p^(k+1), averaged over a valuation law. -/
noncomputable def primitiveAverage (p : ℝ) (m : ℕ → ℝ) (k : ℕ) : ℝ :=
  (p * valuationTail m (k+1) - valuationTail m k) / (p-1)

theorem valuation_tail_sub (m : ℕ → ℝ) (k : ℕ) :
    valuationTail m k - valuationTail m (k+1) = m k := by
  simp only [valuationTail,Finset.sum_range_succ]
  ring

theorem primitive_tail_recovery (p : ℝ) (hp : 1 < p) (m : ℕ → ℝ) (k : ℕ) :
    ((p-1)*primitiveAverage p m k + valuationTail m k)/p = valuationTail m (k+1) := by
  have pn : p ≠ 0 := by linarith
  have pm : p-1 ≠ 0 := by linarith
  unfold primitiveAverage
  field_simp
  ring

theorem point_masses_iff_primitive_averages (p : ℝ) (hp : 1 < p)
    (a : ℕ → ℕ → ℝ) (m : ℕ → ℝ) :
    (∀ k, Tendsto (fun X => a X k) atTop (nhds (m k))) ↔
      ∀ k, Tendsto (fun X => primitiveAverage p (a X) k) atTop (nhds (primitiveAverage p m k)) := by
  constructor
  · intro h
    have tails (k : ℕ) : Tendsto (fun X => valuationTail (a X) k) atTop (nhds (valuationTail m k)) := by
      apply tendsto_const_nhds.sub
      exact tendsto_finsetSum _ (fun i _ => h i)
    intro k
    exact (((tails (k+1)).const_mul p).sub (tails k)).div_const (p-1)
  · intro h
    have tails (k : ℕ) : Tendsto (fun X => valuationTail (a X) k) atTop (nhds (valuationTail m k)) := by
      induction k with
      | zero => simp [valuationTail]
      | succ k ih =>
        simpa only [primitive_tail_recovery p hp] using (((h k).const_mul (p-1)).add ih).div_const p
    intro k
    simpa only [valuation_tail_sub] using (tails k).sub (tails (k+1))

noncomputable def orderShare (p X r : ℕ) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter (fun (d : ℤ) =>
    ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card

noncomputable def predictedOrderShare (p r : ℕ) : ℝ :=
  cohenLenstraWeight p 0 Unit / ∏ i ∈ Finset.range r, ((p : ℝ) - ((p : ℝ)⁻¹)^i)

theorem r1_first_step_iff_primitive_averages :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.H1 ↔
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ k,
      Tendsto (fun X => primitiveAverage p (orderShare p X) k) atTop
        (nhds (primitiveAverage p (predictedOrderShare p) k)) := by
  constructor <;> intro h p _ hp
  · apply (point_masses_iff_primitive_averages p (by exact_mod_cast (Fact.out : p.Prime).one_lt) _ _).mp
    exact h p hp
  · apply (point_masses_iff_primitive_averages p (by exact_mod_cast (Fact.out : p.Prime).one_lt) _ _).mpr
    exact h p hp

end Syxtek.CohenLenstra
