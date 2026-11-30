import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Bounding repeated fundamental discriminants in two prime-norm trace lists -/

namespace Syxtek.CohenLenstra

/-- The two integer traces come from the same fundamental discriminant. -/
def commonTraceDiscriminant (M N f g : ℤ) : Set (ℤ × ℤ) :=
  {z | ∃ D : ℤ, z.1^2 + D*f^2 = 4*M ∧ z.2^2 + D*g^2 = 4*N}

theorem common_trace_factor {M N f g : ℤ} {z : ℤ × ℤ}
    (hz : z ∈ commonTraceDiscriminant M N f g) :
    (g*z.1-f*z.2)*(g*z.1+f*z.2) = 4*(g^2*M-f^2*N) := by
  obtain ⟨D, h₁, h₂⟩ := hz
  linear_combination g^2 * h₁ - f^2 * h₂

/-- For fixed powers and conductors the signed divisor uniquely determines
the trace pair, even when the two pairs have different common discriminants. -/
theorem common_trace_divisor_injective {M N f g : ℤ} (hf : f ≠ 0) (hg : g ≠ 0)
    (distinct : g^2*M ≠ f^2*N) :
    Set.InjOn (fun z : ℤ × ℤ => g*z.1-f*z.2) (commonTraceDiscriminant M N f g) := by
  intro x hx y hy hxy
  change g*x.1-f*x.2 = g*y.1-f*y.2 at hxy
  have fx := common_trace_factor hx
  have fy := common_trace_factor hy
  have hn : g*y.1-f*y.2 ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at fy
    apply distinct
    linarith
  rw [hxy] at fx
  have addEq := mul_left_cancel₀ hn (fx.trans fy.symm)
  apply Prod.ext
  · apply mul_left_cancel₀ hg
    linarith
  · apply mul_left_cancel₀ hf
    linarith

end Syxtek.CohenLenstra
