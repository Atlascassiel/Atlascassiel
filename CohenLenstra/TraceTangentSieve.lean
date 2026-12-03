import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

namespace Syxtek.CohenLenstra.TraceTangentSieve

/-- Evaluate a linear character at the point where its level line is tangent. -/
theorem phase_at_tangent {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    a*(2*(-a/b)+(-b/a)^2)+b*(2*(-b/a)+(-a/b)^2) = -(a^3+b^3)/(a*b) := by
  field_simp
  ring

/-- The two scaled derivatives give the projective normal [z : -1], with u = z cubed. -/
theorem scaled_gradient {R : Type*} [CommRing R] (u : R) :
    2*(2*u+1)*(u+2)^2-12*(2*u+1)^2+18*u*(u+2) = 4*(u-1)^3 ∧
    2*(2*u+1)^2*(u+2)-12*u*(u+2)^2+18*u*(2*u+1) = -4*(u-1)^3 := by
  constructor <;> ring

/-- With x+y = -1 and x*y = 1, the frequency norm is (k squared + k*l + l squared)/3. -/
theorem frequency_norm {R : Type*} [CommRing R] (k l x y : R) :
    (l-k*y)*(k*x-l)+(k^2+k*l+l^2) = k*l*(x+y+1)-k^2*(x*y-1) := by ring

/-- The trace of the frequency cube factors into the three exceptional directions. -/
theorem frequency_cubic {R : Type*} [CommRing R] (k l : R) :
    k^3-k*(k^2+k*l+l^2) = -k*l*(k+l) := by ring

/-- A full affine line of lifts cancels unless the character is constant along the line. -/
theorem affine_line_character {A K : Type*} [CommRing A] [Fintype A] [DecidableEq A]
    [CommRing K] [IsDomain K] (ψ : AddChar A K) (hψ : ψ.IsPrimitive) (c s : A) :
    (∑ t : A, ψ (c+t*s)) = ψ c * (if s=0 then (Fintype.card A : K) else 0) := by
  simp only [AddChar.map_add_eq_mul, ← Finset.mul_sum, AddChar.sum_mulShift s hψ]
  by_cases h : s=0 <;> simp [h]

/-- The character on a nonzero phase level has at most three simple poles. -/
theorem reciprocal_level {K : Type*} [Field K] (a b u : K) (hu : u ≠ 0) (hv : 1+u ≠ 0) :
    (a+b*u)*(1+u+u^2)/(u*(1+u)) = a+b*u+a/u+(b-a)/(1+u) := by
  field_simp
  ring

/-- Twice differencing a cube exposes the integer product used in the eighth moment. -/
theorem cubic_second_difference {R : Type*} [CommRing R] (x h k : R) :
    (x+h+k)^3-(x+h)^3-(x+k)^3+x^3 = 3*h*k*(2*x+h+k) := by ring

end Syxtek.CohenLenstra.TraceTangentSieve
