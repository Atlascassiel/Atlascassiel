import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.TraceIndexSieve

/-- The trace discriminant is monic of degree four in its first coordinate. -/
theorem quartic_projection {R : Type*} [CommRing R] (m n h : R) :
    (m^2-m*n+n^2)^2-4*h*(2*m^3-3*m^2*n-3*m*n^2+2*n^3)+18*h^2*(m^2-m*n+n^2)-27*h^4 =
      m^4+(-2*n-8*h)*m^3+(3*n^2+12*h*n+18*h^2)*m^2+
        (-2*n^3+12*h*n^2-18*h^2*n)*m+n^4-8*h*n^3+18*h^2*n^2-27*h^4 := by ring

/-- The projection can have a repeated root only above three slices away from 2, 3 and h. -/
theorem projection_discriminant {R : Type*} [CommRing R] (n h : R) :
    let b := -2*n-8*h
    let c := 3*n^2+12*h*n+18*h^2
    let d := -2*n^3+12*h*n^2-18*h^2*n
    let e := n^4-8*h*n^3+18*h^2*n^2-27*h^4
    let i := 12*e-3*b*d+c^2
    let j := 72*c*e+9*b*c*d-27*d^2-27*b^2*e-2*c^3
    4*i^3-j^2 = 27*62208*h^2*n^4*(n^2-9*h^2)^3 := by
  dsimp
  ring

/-- On the double-root parametrization the scaled derivative vanishes only at a cube root of one. -/
theorem smooth_parameter_derivative {R : Type*} [CommRing R] (u : R) :
    2*(2*u+1)^2*(u+2)-12*u*(u+2)^2+18*u*(2*u+1) = -4*(u-1)^3 := by ring

def traceQuartic {R : Type*} [CommRing R] (m n h : R) : R :=
  (m^2-m*n+n^2)^2-4*h*(2*m^3-3*m^2*n-3*m*n^2+2*n^3)+18*h^2*(m^2-m*n+n^2)-27*h^4

/-- Factor the two exceptional slices and obtain the third by conjugating the trace. -/
theorem exceptional_slices {R : Type*} [CommRing R] (m n h : R) :
    traceQuartic m 0 h = (m-3*h)^3*(m+h) ∧
    traceQuartic m (3*h) h = m^2*(m^2-14*h*m+81*h^2) ∧
    traceQuartic m n h = traceQuartic (m-n) (-n) h := by
  unfold traceQuartic
  constructor
  · ring
  constructor <;> ring

end Syxtek.CohenLenstra.TraceIndexSieve
