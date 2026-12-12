module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.HesseFrequencies

variable {S : Type*} [CommRing S]

theorem factorization (x y z : S) :
    x^3+y^3+z^3-3*x*y*z =
    (x+y+z)*(x^2+y^2+z^2-x*y-y*z-z*x) := by ring

theorem crossing (x y z : S) (h : x+y+z = 0) (hx : x^2 = y*z) :
    y^2 = z*x ∧ z^2 = x*y := by
  constructor
  · linear_combination (y-x)*h + hx
  · linear_combination (z-x)*h + hx

/-- Primitivity supplies the Bezout relation with x, y^3 and z^3. -/
theorem minor_dvd (x y z b c B C R T i j k : ℤ)
    (h : x*R = b*y^3+c*z^3) (g : x*T = B*y^3+C*z^3)
    (hu : i*x+j*y^3+k*z^3 = 1) : x ∣ b*C-c*B := by
  refine ⟨i*(b*C-c*B)+j*(R*C-c*T)+k*(b*T-B*R), ?_⟩
  linear_combination -(b*C-c*B)*hu + (k*B-j*C)*h + (j*c-k*b)*g

theorem cross_equation (x y z v a b c V A B C t u : ℤ)
    (hy : y ≠ 0) (hz : z ≠ 0)
    (h : a*x^3+b*y^3+c*z^3 = 3*v*x*y*z)
    (g : A*x^3+B*y^3+C*z^3 = 3*V*x*y*z)
    (ht : c*A-a*C = y*t) (hu : a*B-b*A = z*u) :
    t*z^2-u*y^2 = 3*x*(A*v-a*V) := by
  apply mul_left_cancel₀ (mul_ne_zero hy hz)
  linear_combination A*h - a*g - z^3*ht + y^3*hu

theorem axis_case (x y a b s t : ℤ)
    (h : a*x^3+b*y^3 = 0) (hu : s*x^3+t*y^3 = 1) :
    x^3 ∣ b := by
  refine ⟨s*b-t*a, ?_⟩
  linear_combination t*h - b*hu

theorem shift (a b c v x y z j s : S)
    (h : j*(a*b*c-v^3) = s*(a*x^3+b*y^3+c*z^3-3*v*x*y*z)) :
    (j*a*b-s*z^3)*(j*a*c-s*y^3) =
    j^2*a*v^3+s*j*a^2*x^3+s^2*y^3*z^3-3*s*j*a*v*x*y*z := by
  linear_combination j*a*h

theorem eliminate (a b c v x y z : S) :
    (x*y)^3*(a*b*(a*x^3+b*y^3+c*z^3-3*v*x*y*z)-z^3*(a*b*c-v^3)) =
    (a*x^3)*(b*y^3)*(a*x^3+b*y^3-3*(v*x*y*z))+(v*x*y*z)^3 := by ring

theorem second_order (E F T : S) :
    (T+E)*(T+F)*((T+E)+(T+F)-3*T)+T^3 =
    T*(E^2+E*F+F^2)+E*F*(E+F) := by ring

theorem redundant (l h A B M i j : ℤ) (hl : M ∣ l-A)
    (hp : M ∣ l*h-A*B) (hu : i*l+j*M = 1) : M ∣ h-B := by
  rcases hl with ⟨p, h₁⟩
  rcases hp with ⟨q, h₂⟩
  refine ⟨i*(q-p*B)+j*(h-B), ?_⟩
  linear_combination i*h₂ - (i*B)*h₁ - (h-B)*hu

end Syxtek.CohenLenstra.HesseFrequencies

#print axioms Syxtek.CohenLenstra.HesseFrequencies.factorization
#print axioms Syxtek.CohenLenstra.HesseFrequencies.crossing
#print axioms Syxtek.CohenLenstra.HesseFrequencies.minor_dvd
#print axioms Syxtek.CohenLenstra.HesseFrequencies.cross_equation
#print axioms Syxtek.CohenLenstra.HesseFrequencies.axis_case
#print axioms Syxtek.CohenLenstra.HesseFrequencies.shift
#print axioms Syxtek.CohenLenstra.HesseFrequencies.eliminate
#print axioms Syxtek.CohenLenstra.HesseFrequencies.second_order
#print axioms Syxtek.CohenLenstra.HesseFrequencies.redundant
