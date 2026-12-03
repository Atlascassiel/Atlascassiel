import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.IntegralTraceFibers

/-- Discriminant of the cyclic cubic attached to a trace-zero orbit with third entry -u-v. -/
theorem orbit_discriminant {R : Type*} [CommRing R] (u v : R) :
    let w := -u-v
    ((u-v)*(v-w)*(w-u))^2+27*(u*v*w)^2 = 4*(-(u*v+v*w+w*u))^3 := by
  dsimp
  ring

/-- The Vandermonde and the norm agree modulo two, also at ramified primes. -/
theorem orbit_parity {R : Type*} [CommRing R] (u v : R) :
    let w := -u-v
    (u-v)*(v-w)*(w-u)-u*v*w = 2*(-u^3-u^2*v+2*u*v^2+v^3) := by
  dsimp
  ring

/-- The two Eisenstein conjugates give four times the cube before division by two. -/
theorem resolvent_norm {R : Type*} [CommRing R] (a b c s : R)
    (hs : s^2 = -3) (hd : c^2+27*b^2=4*a^3) :
    (c+3*s*b)*(c-3*s*b) = 4*a^3 := by
  linear_combination hd - 9*b^2*hs

/-- Cardano's subtraction recovers the depressed cubic. -/
theorem recover_cubic {R : Type*} [CommRing R] (u v : R) :
    (u-v)^3+3*(u*v)*(u-v) = u^3-v^3 := by ring

/-- Two mixed relative traces recover the coordinates in a cyclic orbit basis. -/
theorem invert_trace_pairings {R : Type*} [CommRing R] (a x y : R) :
    2*a*(2*a*x-a*y)+a*(-a*x+2*a*y)=3*a^2*x ∧
    a*(2*a*x-a*y)+2*a*(-a*x+2*a*y)=3*a^2*y := by
  constructor <;> ring

/-- Sum of the squared absolute values after substituting the conjugate coefficients. -/
theorem orbit_length {R : Type*} [CommRing R] (u v p t w : R) (hw : w^2+w+1=0) :
    (u-v)*(p-t)+(u*w^2-v*w)*(p*w-t*w^2)+(u*w-v*w^2)*(p*w^2-t*w)
      = 3*(u*p+v*t) := by
  linear_combination (2*(w-1)*(u*p+v*t)-(w^2-w+1)*(u*t+v*p))*hw

end Syxtek.CohenLenstra.IntegralTraceFibers
