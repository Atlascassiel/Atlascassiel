import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.QuinticPairSpecialization

/-- The cubic terms cancel in the two-abscissa construction. -/
theorem shared_cubic {R : Type*} [CommRing R] (z t A B : R) :
    (4*(t^2*z)^3+A*(t^2*z)+B)-t^6*(4*z^3+A*z+B) =
      A*z*t^2*(1-t^4)+B*(1-t^6) := by
  ring

/-- The degree-four divisor of the marked abscissa in the first parameter. -/
theorem first_support {R : Type*} [CommRing R] (r s : R) :
    (-2501*r^4-2129*r^2*s^2-2129*s^4)-5*(1116*s^2*(r^2+s^2)) =
      -(2501*r^4+7709*r^2*s^2+7709*s^4) := by
  ring

def cofactor {R : Type*} [CommRing R] (r s : R) : R :=
  6255001*(r^12+s^12)+18765003*(r^10*s^2+r^2*s^10)+
    24660294*(r^8*s^4+r^4*s^8)+18045583*r^6*s^6

/-- The field squareclass comes from a degree-fourteen form. -/
theorem discriminant_factorization {R : Type*} [CommRing R] (r s : R) :
    let a := -2501*r^4-2129*r^2*s^2-2129*s^4
    let b := 1116*s^2*(r^2+s^2)
    b*(4*a^3-4*a^2*b-40*a*b^2-79*b^3) =
      -11164464*s^2*(r^2+s^2)*cofactor r s := by
  dsimp [cofactor]
  ring

/-- At a divisor of r² + s² only the final square term survives. -/
theorem gaussian_cofactor {R : Type*} [CommRing R] (r s : R) :
    cofactor r s - 2501^2*s^12 = (r^2+s^2)*
      (6255001*r^10+12510002*r^8*s^2+12150292*r^6*s^4+
        5895291*r^4*s^6+18765003*r^2*s^8) := by
  dsimp [cofactor]
  ring

/-- The two columns of the Artin matrix from the six prime-ideal readings. -/
theorem seed_columns :
    ((2+2+0,2+1+2) : ZMod 5 × ZMod 5) = (4,0) ∧
    ((4+2+4,3+2+2) : ZMod 5 × ZMod 5) = (0,2) := by
  decide

/-- Each vector in the target is reached by the marked two-dimensional space. -/
theorem seed_section :
    ∀ v : ZMod 5 × ZMod 5, (4*(4*v.1),2*(3*v.2)) = v := by
  decide

end Syxtek.CohenLenstra.QuinticPairSpecialization
