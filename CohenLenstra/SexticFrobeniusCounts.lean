import Mathlib

namespace Syxtek.CohenLenstra.SexticFrobeniusCounts

def roots (q : ℕ) (z : ℤ) : ℕ :=
  ((List.range q).filter fun y => (((y : ℤ)^2 - z) % (q : ℤ)) == 0).length

def linearCount (q : ℕ) : ℕ :=
  roots q (-3) + ((List.range q).map fun n =>
    let x : ℤ := n
    roots q (-3*(x^6-56*x^3+676))).sum

def quadraticValueNorm (u a b : ℤ) : ℤ :=
  let c := a^3+3*a*b^2*u
  let d := 3*a^2*b+b^3*u
  let s := -3*(c^2+u*d^2-56*c+676)
  let t := -3*(2*c*d-56*d)
  s^2-u*t^2

def quadraticCount (q : ℕ) (u : ℤ) : ℕ :=
  2 + ((List.range q).map fun a =>
    ((List.range q).map fun b => roots q (quadraticValueNorm u a b)).sum).sum

theorem five : (roots 5 2, linearCount 5, quadraticCount 5 2) = (0, 6, 28) := by decide

theorem seven : (roots 7 3, linearCount 7, quadraticCount 7 3) = (0, 4, 52) := by decide

theorem eleven : (roots 11 2, linearCount 11, quadraticCount 11 2) = (0, 12, 166) := by decide

theorem order_bound {n : ℕ} (h₅ : n ∣ 27) (h₁₁ : n ∣ 144) : n ∣ 9 := by
  exact Nat.dvd_gcd h₅ h₁₁

end Syxtek.CohenLenstra.SexticFrobeniusCounts
