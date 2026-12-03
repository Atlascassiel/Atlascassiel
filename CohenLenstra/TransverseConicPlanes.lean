import Mathlib.Tactic

namespace Syxtek.CohenLenstra.TransverseConicPlanes

/-- The prescribed shift has cube norm. -/
theorem shifted_norm {R : Type*} [CommRing R] (l b : R) :
    1 + b*(l^3*b^2 + (3*l^2-1)*b + 3*l) + b^2 = (1+l*b)^3 := by
  ring

/-- Centering either quadratic trace gives the two coordinates on the conic. -/
theorem centered_trace {R : Type*} [CommRing R] (l b : R) :
    (2*l^3*b+3*l^2-1)^2 =
      4*l^3*(l^3*b^2+(3*l^2-1)*b+3*l)+1-6*l^2-3*l^4 := by
  ring

/-- At a prime dividing 1+l*b the scaled trace reduces to l^2-1. -/
theorem scaled_shift_trace {R : Type*} [CommRing R] (l b : R) :
    l*(l^3*b^2+(3*l^2-1)*b+3*l+2*b) =
      l^2*((1+l*b)^2+(1+l*b)+1)+(1+l*b)-1 := by
  ring

/-- Using both roots of one trace polynomial forces a cube relation. -/
theorem same_slope_relation {R : Type*} [CommRing R] (a b c B u : R)
    (hs : b+c=a^3-3*a) (hp : b*c=3*a^2-a^3*B) (hu : u^2-B*u+1=0) :
    u*(u+b)*(u+c)=(u-a)^3 := by
  linear_combination u^2*hs + u*hp + a^3*hu

/-- The numerator of the rational parametrization has the indicated norm. -/
theorem conic_ratio_norm {R : Type*} [CommRing R] (k z : R) :
    (1+k*z^2)^2-k*(2*z)^2 = (1-k*z^2)^2 := by
  ring

/-- The three recorded cubic characters detect every linear relation. -/
theorem residue_independence {R : Type*} [CommRing R] (a b c : R)
    (h1 : 2*a+c=0) (h2 : a+b=0) (h3 : a+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  exact ⟨by linear_combination h1-h3, by linear_combination -h1+h2+h3,
    by linear_combination -h1+2*h3⟩

/-- Cubic residue powers at the three chosen split primes. -/
theorem seed_cubic_powers :
    ((31 : ZMod 61)^20=13 ∧ (31+1295820 : ZMod 61)^20=1 ∧ (31+15633 : ZMod 61)^20=47) ∧
    ((114 : ZMod 127)^42=107 ∧ (114+1295820 : ZMod 127)^42=107 ∧
      (114+15633 : ZMod 127)^42=1) ∧
    ((192 : ZMod 229)^76=134 ∧ (192+1295820 : ZMod 229)^76=1 ∧
      (192+15633 : ZMod 229)^76=134) := by
  decide

/-- For the integral seed, equality of two traces gives a fixed Pell norm. -/
theorem integral_pell_norm {R : Type*} [CommRing R] (b c : R)
    (h : 8*b^2+11*b+6=216*c^2+107*c+18) :
    (432*c+107)^2-3*(3*(16*b+11))^2 = -2186 := by
  linear_combination -864*h

end Syxtek.CohenLenstra.TransverseConicPlanes
