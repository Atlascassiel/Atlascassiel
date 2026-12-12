module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.FourProjections

variable {S : Type*} [CommRing S]

/-- Tangent section after scaling the short zero to (1,1,1). -/
theorem tangent (A B V n t : S) :
    A*(n+t*(B-V))^3+B*(n-t*(A-V))^3+(3*V-A-B)*n^3
      -3*V*(n+t*(B-V))*(n-t*(A-V))*n =
    (A*B*(3*V-A-B)-V^3)*t^2*(t*(A-B)-3*n) := by ring

theorem transfer (A B V n t : S) :
    t^2*(t*(A-B)-3*n) + t^3*(3*V-A-B-B) +
      3*t^2*(n+t*(B-V)) = 0 := by ring

theorem flex (A V C X Y Z : S) (h : A*(X-Y) = V*Z) :
    A^2*(A*X^3-A*Y^3+C*Z^3-3*V*X*Y*Z) = (V^3+A^2*C)*Z^3 := by
  linear_combination ((A*(X-Y))^2+A*(X-Y)*(V*Z)+(V*Z)^2+3*A^2*X*Y)*h

theorem resultant (A v : S) :
    (2*A+v^3)^3-27*v^3*A^2 = (8*A+v^3)*(A-v^3)^2 := by ring

/-- Valuations of the modulus, fourth coordinate, two coefficients,
    index and 3, respectively. -/
theorem index_gain (k m a b i e f : ℕ)
    (hp : k ≤ 3*m ∨ b+2*a ≤ 3*m)
    (hi : k ≤ i+b+2*a+m+2*e)
    (hs : (2*b ≤ k ∧ k ≤ 3*i+b+3*a+3*f) ∨ k ≤ 9*i+3*a) :
    9*k ≤ 9*i+8*min k (25*m+2*e)+9*a+18*e+9*f := by omega

theorem four_costs (S : ℕ) (h : 5 ≤ S) :
    2*(S+2)+1 ≤ 3*S ∧ 2*S+1 ≤ 2*S+5 ∧
    2*(5+2+2+2)+2 = 4*(2+2+2) := by omega

theorem shifts (d a b c x y z v : S)
    (h : d*a*b*c+3*v*x*y*z = d*v^3+a*x^3+b*y^3+c*z^3) :
    a*(d*b*c-x^3)+b*(d*a*c-y^3)+c*(d*a*b-z^3) =
    d*(2*a*b*c+v^3)-3*v*x*y*z := by linear_combination h

def cubic (a b c v x y z : S) : S :=
  a*x^3+b*y^3+c*z^3-3*v*x*y*z

theorem second_difference (a b c v x y z l k h : S) :
    cubic a b c v (x+l) (y+k) (z+h) + cubic a b c v (x-l) (y-k) (z-h)
      - 2*cubic a b c v x y z =
    6*((a*l^2-v*k*h)*x+(b*k^2-v*l*h)*y+(c*h^2-v*l*k)*z) := by
  unfold cubic
  ring

/-- Replace the last coefficient by the one giving zero modulus. -/
theorem slab (a b c v x y z r t : S)
    (hr : a*r^3 = b) (ht : a^2*b*t^3 = v^3) (hv : a*r*t = v) :
    a^2*b*(x+r*y+t*z)*((x-r*y)^2+(x-t*z)^2+(r*y-t*z)^2) =
    2*(a*b*cubic a b c v x y z - (a*b*c-v^3)*z^3) := by
  unfold cubic
  linear_combination 2*a*b*y^3*hr + 2*z^3*ht - 6*a*b*x*y*z*hv

end Syxtek.CohenLenstra.FourProjections

#print axioms Syxtek.CohenLenstra.FourProjections.tangent
#print axioms Syxtek.CohenLenstra.FourProjections.transfer
#print axioms Syxtek.CohenLenstra.FourProjections.flex
#print axioms Syxtek.CohenLenstra.FourProjections.resultant
#print axioms Syxtek.CohenLenstra.FourProjections.index_gain
#print axioms Syxtek.CohenLenstra.FourProjections.four_costs
#print axioms Syxtek.CohenLenstra.FourProjections.shifts
#print axioms Syxtek.CohenLenstra.FourProjections.second_difference
#print axioms Syxtek.CohenLenstra.FourProjections.slab
