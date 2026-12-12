module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra

theorem missing_row_product {F : Type*} [CommRing F] (a b c v x y z : F) :
    a*(b*x*z*(c*x*y-v*z^2) + c*x*y*(b*x*z-v*y^2) -
        (b*x*z-v*y^2)*(c*x*y-v*z^2)) =
      y*z*((a*b*c-v^3)*x^2-v^2*(a*y*z-v*x^2)) := by ring

theorem first_lift {F : Type*} [CommRing F] (v y z d p V W i k : F) :
    v*y^2*(W+p*k)+v*z^2*(V+p*i)+d*(V+p*i)*(W+p*k)
      -(v*y^2*W+v*z^2*V+d*V*W) =
    p*((v*z^2+d*W)*i+(v*y^2+d*V)*k+d*p*i*k) := by ring

end Syxtek.CohenLenstra

#print axioms Syxtek.CohenLenstra.missing_row_product
#print axioms Syxtek.CohenLenstra.first_lift
