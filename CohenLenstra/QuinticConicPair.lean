import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.QuinticConicPair

theorem horizontal_difference {R : Type*} [CommRing R] (x z : R) :
    (x^3-x^2-10*x)-(z^3-z^2-10*z) = (x-z)*(x^2+x*z+z^2-x-z-10) := by
  ring

theorem conic_parameter {R : Type*} [CommRing R] (r s : R) :
    let a := 8*r^2-7*r*s-10*s^2
    let b := -10*r^2-13*r*s+5*s^2
    let d := 3*(r^2+r*s+s^2)
    a^2+a*b+b^2-(a+b)*d-10*d^2 = 0 := by
  dsimp
  ring

theorem first_support {R : Type*} [CommRing R] (r s : R) :
    (8*r^2-7*r*s-10*s^2)-5*(3*(r^2+r*s+s^2)) = -(7*r^2+22*r*s+25*s^2) := by
  ring

theorem second_support {R : Type*} [CommRing R] (r s : R) :
    (-10*r^2-13*r*s+5*s^2)-5*(3*(r^2+r*s+s^2)) = -(25*r^2+28*r*s+10*s^2) := by
  ring

theorem field_form {R : Type*} [CommRing R] (r s : R) :
    let a := 8*r^2-7*r*s-10*s^2
    let b := 3*(r^2+r*s+s^2)
    b*(4*a^3-4*a^2*b-40*a*b^2-79*b^3) = -3*(r^2+r*s+s^2)*
      (3733*r^6+14439*r^5*s+13866*r^4*s^2-7133*r^3*s^3-
        2334*r^2*s^4+7959*r*s^5+3733*s^6) := by
  dsimp
  ring

theorem seed_artin :
    ((3+4,1+2) : ZMod 5 × ZMod 5) = (2,3) ∧
    ((2+3,1+2) : ZMod 5 × ZMod 5) = (0,3) ∧ (2*3-0*3 : ZMod 5) = 1 := by
  decide

end Syxtek.CohenLenstra.QuinticConicPair
