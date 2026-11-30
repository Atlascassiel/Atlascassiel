import Mathlib

/-! # A change of ring and a localization in ordinary class-group moments -/

namespace Syxtek.CohenLenstra

open Filter Topology
open scoped BigOperators

theorem elementary_rank_drift (p T : ℚ) (hp : p ≠ 0) (hT : T ≠ 0) :
    (1 / (p*T^2)) * (p*T-T) + (1-1/T)^2 * (T/p-T) = (p-1)/p * (2-T) := by
  field_simp
  ring

theorem cubic_secondary_factors (z : ℝ) (hz : 0 ≤ z) :
    let a := (1+z)^3 / 6
    let b := (1+z^3) / 3
    let f := (1+z)^2 / (1+z^2)
    (a+b+z*(1+z))/(a+b) = f ∧ a/(a+b) = f/3 := by
  dsimp
  have h : (1+z)^3 / 6 + (1+z^3) / 3 ≠ 0 := by positivity
  have h' : 1+z^2 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

/-- The indices label target groups. The smaller targets are the quotients by each
nonidentity element, counted with multiplicity. -/
theorem surjection_means_of_zero_change {ι : Type*} (size : ι → ℕ)
    (quotient : (i : ι) → Fin (size i - 1) → ι)
    (pos : ∀ i, 0 < size i)
    (smaller : ∀ i g, size (quotient i g) < size i)
    (before after : ι → ℕ → ℝ)
    (unit : ∀ i, size i = 1 → Tendsto (before i) atTop (𝓝 1))
    (identity : ∀ i X, (size i : ℝ) * after i X =
      before i X + ∑ g, before (quotient i g) X)
    (stationary : ∀ i, Tendsto (fun X => after i X - before i X) atTop (𝓝 0)) :
    ∀ i, Tendsto (before i) atTop (𝓝 1) := by
  have step (N : ℕ) : ∀ i, size i ≤ N → Tendsto (before i) atTop (𝓝 1) := by
    induction N with
    | zero =>
      intro i hi
      have := pos i
      omega
    | succ N ih =>
      intro i hi
      by_cases h : size i ≤ N
      · exact ih i h
      by_cases one : size i = 1
      · exact unit i one
      have two : 2 ≤ size i := by have := pos i; omega
      have nz : (size i : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast one)
      have ncast : ((size i - 1 : ℕ) : ℝ) = (size i : ℝ)-1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have sumcv : Tendsto (fun X => ∑ g, before (quotient i g) X) atTop
          (𝓝 ((size i : ℝ)-1)) := by
        have tr := tendsto_finsetSum (Finset.univ : Finset (Fin (size i-1)))
          (fun g _ => ih (quotient i g) (by have := smaller i g; omega))
        simpa [ncast] using tr
      have lim := ((sumcv.sub ((stationary i).const_mul (size i : ℝ))).div_const
        ((size i : ℝ)-1))
      have eqfun (X : ℕ) :
          ((∑ g, before (quotient i g) X) - (size i : ℝ) * (after i X - before i X)) /
              ((size i : ℝ)-1) = before i X := by
        apply (div_eq_iff nz).mpr
        linarith [identity i X]
      simpa only [mul_zero,sub_zero,div_self nz,eqfun] using lim
  exact fun i => step (size i) i le_rfl

end Syxtek.CohenLenstra
