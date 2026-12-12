import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! A finite expansion and a bound on its omitted absolute mass. -/

namespace Syxtek.ShortPeriods

variable {ι : Type*} [DecidableEq ι]

def term (s a : Finset ι) (c u : ι → ℝ) :=
  (∏ p ∈ a, c p) * ∏ p ∈ s \ a, u p

theorem expand (s : Finset ι) (P U : ι → ℝ) :
    (∏ p ∈ s, P p) = ∑ a ∈ s.powerset, term s a (fun p => -(U p - P p)) U := by
  unfold term
  rw [← Finset.prod_add]
  simp

theorem weight (s a : Finset ι) (c u w : ι → ℝ) :
    (∏ p ∈ a, w p) * term s a c u = term s a (fun p => w p * c p) u := by
  simp only [term, Finset.prod_mul_distrib, mul_assoc]

theorem tail (s : Finset ι) (c u w : ι → ℝ) (T : ℝ)
    (hc : ∀ p, 0 ≤ c p) (hu : ∀ p, 0 ≤ u p) (hw : ∀ p, 0 ≤ w p) :
    T * (∑ a ∈ s.powerset, if T < ∏ p ∈ a, w p then term s a c u else 0) ≤
       ∏ p ∈ s, (w p * c p + u p) := by
  rw [Finset.mul_sum, Finset.prod_add]
  apply Finset.sum_le_sum
  intro a _
  change _ ≤ term s a (fun p => w p * c p) u
  rw [← weight]
  have hn : 0 ≤ term s a c u := mul_nonneg (Finset.prod_nonneg fun i _ => hc i)
    (Finset.prod_nonneg fun i _ => hu i)
  split
  · exact mul_le_mul_of_nonneg_right (le_of_lt ‹_›) hn
  · rw [mul_zero]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hw i) hn

theorem period (b d g a r h : ℕ) (ha : a ≤ b) (hb : b ≤ h) (hd : d ≤ h) :
    12 * (a*d)^2 * (b*g) * r ≤ 12 * h^4 * (b*g*r) := by
  rw [mul_assoc (12 * (a*d)^2)]
  apply Nat.mul_le_mul_right
  rw [show h^4 = (h*h)^2 by ring]
  exact Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (Nat.mul_le_mul (ha.trans hb) hd) 2)

end Syxtek.ShortPeriods

#print axioms Syxtek.ShortPeriods.expand
#print axioms Syxtek.ShortPeriods.weight
#print axioms Syxtek.ShortPeriods.tail
#print axioms Syxtek.ShortPeriods.period
