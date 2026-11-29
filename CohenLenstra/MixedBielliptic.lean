import Mathlib.Tactic

/-!
# Polynomial identities for two degree-two maps to elliptic curves

The curve is y² = sextic x. Both displayed covers and their action under
x ↦ -x can be read directly from the identities below.
-/

namespace Syxtek.CohenLenstra.MixedBielliptic

variable {R : Type*} [CommRing R]

def sextic (x : R) : R := -(24*x^6 + 1943*x^4 + 52506*x^2 + 472311)
def firstX (x : R) : R := -5829 - 216*x^2
def secondNumerator (x : R) : R := -17502*x^2 - 472311

def binarySextic (a b : R) : R :=
  -(24*a^6 + 1943*a^4*b^2 + 52506*a^2*b^4 + 472311*b^6)

theorem elliptic_identities (x : R) :
    648^2 * sextic x = (firstX x)^3 + 139941 * firstX x + 543775734 ∧
    472311^2 * sextic x = (secondNumerator x)^3 - 1259739 * secondNumerator x * x^4 -
      14699579274 * x^6 := by
  dsimp [sextic,firstX,secondNumerator]
  constructor <;> ring

theorem negative_at_real_parameters (x : ℝ) : sextic x < 0 := by
  dsimp [sextic]
  have h : 0 < 24*x^6 + 1943*x^4 + 52506*x^2 + 472311 := by positivity
  linarith

theorem representation_bounds (a b : ℝ) :
    24*a^6 ≤ -binarySextic a b ∧ 24*b^6 ≤ -binarySextic a b := by
  have h₁ : 0 ≤ a^4*b^2 := by positivity
  have h₂ : 0 ≤ a^2*b^4 := by positivity
  have h₃ : 0 ≤ a^6 := by positivity
  have h₄ : 0 ≤ b^6 := by positivity
  dsimp [binarySextic]
  constructor <;> linarith

end Syxtek.CohenLenstra.MixedBielliptic
