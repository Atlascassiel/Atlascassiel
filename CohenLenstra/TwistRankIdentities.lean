import Mathlib.Tactic

/-! # Rank parity and cubic pairs for quadratic twists of the curve of conductor 27 -/

namespace Syxtek.CohenLenstra

/-- Two adjacent class ranks and a local quotient of dimension at most one
leave one possible Selmer rank in each parity. -/
theorem twist_rank_of_parity (imag real sel : ℕ)
    (reflection : real ≤ imag) (gap : imag ≤ real+1)
    (incl : imag+real ≤ sel) (localBound : sel ≤ imag+real+1) :
    (sel % 2 = 0 → sel = 2*imag) ∧ (sel % 2 = 1 → sel = 2*real+1) := by
  omega

/-- Norms of the tangent-line evaluations at the two independent 3-torsion points. -/
theorem twist_tangent_norms {R : Type*} [CommRing R] (x y d : R)
    (curve : y^2 = x^3+16*d^3) :
    y^2-16*d^3 = x^3 ∧ y^2+12*d*(x+2*d)^2 = (x+4*d)^3 := by
  constructor <;> rw [curve] <;> ring

/-- A field with m corresponding cubic fields contributes one unit, eight
per cubic field, and eight per unordered pair to the squared 3-torsion size. -/
theorem twist_square_cubic_pairs (m : ℕ) : (1+2*m)^2 = 1+8*m+8*m.choose 2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 2
  cases m with
  | zero => decide
  | succ k =>
    simp [Nat.descFactorial_succ,Nat.factorial_succ] at h
    nlinarith

end Syxtek.CohenLenstra
