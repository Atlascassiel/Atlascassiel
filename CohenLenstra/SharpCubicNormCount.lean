import Mathlib

namespace Syxtek.CohenLenstra.SharpCubicNormCount

/-- The conductor Euler factor at the secondary pole equals the cubic-field factor. -/
theorem secondary_prime_factor (p r : ℝ) (hp : 1 < p) :
    (1 - 2/p^2 + 1/p^3) * (1-r/(p^2+p-1)) =
      (1-1/p^2) * (1-(r+1)/(p*(p+1))) := by
  have h₀ : p ≠ 0 := by linarith
  have h₁ : p+1 ≠ 0 := by linarith
  have hd : p^2+p-1 ≠ 0 := by nlinarith [sq_nonneg p]
  generalize he : p^2+p-1 = d at hd ⊢
  field_simp [h₀, h₁, hd]
  rw [← he]
  ring

/-- Duplication and reflection, with zeta(2), give the archimedean factor. -/
theorem archimedean_secondary_factor (π s r g₁ g₂ g₆ z : ℝ)
    (hs : 0 < s) (hr : 0 < r) (hg : 0 < g₂) (hz : 0 < z)
    (hdup : g₆ * g₂ = r * s * g₁)
    (href : g₁ * g₂ * Real.sqrt 3 = 2*π)
    (hsq : s^2 = π) (hzeta : 6*z = π^2) :
    s*g₆ / (r*g₂*z) = 4*Real.sqrt 3 / g₂^3 := by
  have h₃ : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have h : g₁*g₂=2*π*Real.sqrt 3/3 := by
    linear_combination (Real.sqrt 3/3) * href - (g₁*g₂/3) * h₃
  have hcore : s*g₆*g₂^2 = 4*Real.sqrt 3*r*z := by
    linear_combination s*g₂*hdup + r*s^2*h + (2*r*Real.sqrt 3/3)*(π*hsq-hzeta)
  calc
    _ = (s*g₆*g₂^2)/((r*z)*g₂^3) := by field_simp
    _ = _ := by rw [hcore]; field_simp

/-- Every error of the bounded rectangle sieve saves at least 1/90 at Z=X^(1/18). -/
theorem sieve_exponents (z : ℝ) (hz : z ≤ 1/18) :
    1/2+3*z+3/20 ≤ 5/6-1/90 ∧
    (9/2)*z+3*(3/20) ≤ 5/6-1/90 ∧
    5/6+(5/2)*z-3/20 ≤ 5/6-1/90 ∧
    2/3+2*z ≤ 5/6-1/90 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Both terms of the ideal-pair bound are small enough through the same product cutoff. -/
theorem secondary_pair_range (e : ℝ) :
    (3/2)*e-1/3 < 5/6 ∧ 3*e-3/2 < 5/6 ↔ e < 7/9 := by
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

end Syxtek.CohenLenstra.SharpCubicNormCount
