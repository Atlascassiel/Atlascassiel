import Mathlib

/-! One-sided cubic counts and the frequency of large valuations.
Syxtek (@Atlascassiel), working with Codex. -/

namespace Syxtek.CohenLenstra.ValuationCubicTails

open Filter
open scoped BigOperators

/-- The cubic marks on fields beyond a cutoff dominate the number of
those fields by a factor of at least two. The same algebra works with
any constant b, using b = p - 1 for epimorphisms to C_p. -/
theorem tail_step (b N total marks ordinary tail nextTail : ℝ)
    (rest : b * nextTail ≤ total - marks) (split : ordinary + tail = N) :
    b * nextTail ≤ tail - (N-total) + (ordinary-marks) := by linarith

/-- A constant upper bound on all cumulative deficits through k controls
the tail at k and the total deficit simultaneously. -/
theorem iterated_two (T H : ℕ → ℝ) (B h : ℝ) (k : ℕ)
    (step : ∀ i < k, 2*T (i+1) ≤ T i - B + H i)
    (bound : ∀ i < k, H i ≤ h) :
    (2:ℝ)^k * T k + (2^k-1)*(B-h) ≤ T 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have before := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      (fun i hi => bound i (Nat.lt_succ_of_lt hi))
    have now : 2*T (k+1) ≤ T k - B + h :=
      (step k (Nat.lt_succ_self k)).trans (by linarith [bound k (Nat.lt_succ_self k)])
    have scaled := mul_le_mul_of_nonneg_left now (by positivity : 0 ≤ (2:ℝ)^k)
    rw [pow_succ]
    linarith only [before,scaled]

/-- If the normalized errors eventually have arbitrarily small upper
bounds at each fixed k, valuations have a geometric upper tail. -/
theorem geometric_upper (b : ℝ) (hb : 2 ≤ b) (T e : ℕ → ℕ → ℝ)
    (base : ∀ x, T 0 x ≤ 1)
    (step : ∀ k x, b*T (k+1) x ≤ T k x + e k x)
    (one_sided : ∀ k (ε : ℝ), 0 < ε → ∀ᶠ x in atTop, e k x ≤ ε)
    (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x in atTop, T k x ≤ (b^k)⁻¹ + ε := by
  have pos : 0 < b := by linarith
  induction k with
  | zero =>
    exact Eventually.of_forall fun x => by simpa using (base x).trans (by linarith : (1:ℝ) ≤ 1+ε)
  | succ k ih =>
    filter_upwards [ih,one_sided k ε he] with x hx herr
    apply le_of_mul_le_mul_left (a := b) _ pos
    have cancel : b*(b^(k+1))⁻¹ = (b^k)⁻¹ := by rw [pow_succ]; field_simp
    rw [mul_add,cancel]
    have slack : 2*ε ≤ b*ε := mul_le_mul_of_nonneg_right hb he.le
    linarith only [step k x,hx,herr,slack]

end Syxtek.CohenLenstra.ValuationCubicTails
