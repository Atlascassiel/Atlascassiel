import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local congruences for signed divisors of pairs of quadratic norm identities. -/

namespace Syxtek.CohenLenstra.PairLatticeCongruences

theorem divisor_congruences (d a b x u m n t f : ℤ) (k : ℕ)
    (first : x^2 + d*(m*t)^2 = 4*a^k)
    (second : u^2 + d*(n*t)^2 = 4*b^k)
    (hf : f = n*x-m*u) :
    (m ∣ f^2-4*n^2*a^k) ∧ (n ∣ f^2-4*m^2*b^k) ∧
    (f ∣ 4*(n^2*a^k-m^2*b^k)) := by
  subst f
  constructor
  · refine ⟨m*u^2-2*n*x*u-n^2*d*m*t^2, ?_⟩
    linear_combination n^2*first
  constructor
  · refine ⟨n*x^2-2*m*x*u-m^2*d*n*t^2, ?_⟩
    linear_combination m^2*second
  · refine ⟨n*x+m*u, ?_⟩
    linear_combination m^2*second - n^2*first

/-- If there are no admissible slopes, the origin is still a solution. -/
theorem homogeneous_locus {F : Type*} [Field F] (k : ℕ)
    {m n a b : F} (hm : m ≠ 0) :
    n^2*a^(k+1) = m^2*b^(k+1) ↔
      (a=0 ∧ b=0) ∨ ∃ s : F, b=s*a ∧ m^2*s^(k+1)=n^2 := by
  constructor
  · intro h
    by_cases ha : a=0
    · left
      refine ⟨ha, ?_⟩
      by_contra hb
      have hz : m^2*b^(k+1)=0 := by rw [← h,ha]; simp
      exact (mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero (k+1) hb)) hz
    · right
      refine ⟨b/a, (div_mul_cancel₀ b ha).symm, ?_⟩
      apply mul_right_cancel₀ (pow_ne_zero (k+1) ha)
      calc
        (m^2*(b/a)^(k+1))*a^(k+1) = m^2*((b/a)*a)^(k+1) := by rw [mul_pow]; ring
        _ = n^2*a^(k+1) := by rw [div_mul_cancel₀ b ha]; exact h.symm
  · rintro (⟨rfl,rfl⟩ | ⟨s,rfl,hs⟩)
    · simp
    · rw [mul_pow, ← hs]
      ring

theorem line_difference {F : Type*} [CommRing F] (k : ℕ)
    {n m s a b c e : F} (first : b=s*a) (second : e=s*c)
    (slope : n^2=m^2*s^k) : n^2*(a-c)^k=m^2*(b-e)^k := by
  rw [first,second,← mul_sub,mul_pow,slope]
  ring

end Syxtek.CohenLenstra.PairLatticeCongruences
