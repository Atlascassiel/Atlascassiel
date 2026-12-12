module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.CubeLifts

variable {R : Type*} [CommRing R]

def det (a b c v : R) := a*b*c-v^3
def g (a b c v x y z : R) := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z
def F (a b c v x y z : R) :=
  g a b c v x y z ^ 2 -
  4*det a b c v*(c*x^3*y^3+b*x^3*z^3+a*y^3*z^3-3*v*(x*y*z)^2)
def H (a b c v x y z : R) :=
  g a b c v x y z*(b*c*x^2-v^2*y*z) -
  2*det a b c v*(x^2*(c*y^3+b*z^3)-2*v*x*y^2*z^2)

set_option maxHeartbeats 1600000 in
theorem tangent (a b c v x y z : R) :
    let r := H a b c v x y z
    let s := H b c a v y z x
    let t := H c a b v z x y
    y*(a*r^2-v*s*t)-x*(b*s^2-v*r*t) =
      F a b c v x y z*det a b c v*(b*x^3-a*y^3)*(c*x*y-v*z^2) := by
  unfold F H g det
  ring

theorem euler (a b c v x y z : R) :
    x*H a b c v x y z+y*H b c a v y z x+z*H c a b v z x y =
      F a b c v x y z := by
  unfold H F g det
  ring

theorem dot_cross (x y z r s t u v w : R) :
    x*(r*u+s*v+t*w)=(x*r+y*s+z*t)*u-s*(y*u-x*v)-t*(z*u-x*w) := by ring

theorem first_change (a b c v x y z r s t l p : R) :
    let C := fun i j k => a*i^3+b*j^3+c*k^3-3*v*i*j*k
    C (l*x+p*r) (l*y+p*s) (l*z+p*t) =
      l^3*C x y z + 3*l^2*p*((a*x^2-v*y*z)*r+(b*y^2-v*x*z)*s+(c*z^2-v*x*y)*t) +
      3*l*p^2*(a*x*r^2+b*y*s^2+c*z*t^2-v*(x*s*t+y*r*t+z*r*s)) + p^3*C r s t := by ring

theorem fourth (x y z : R) :
    let s := x+y+z
    let j := x*y+y*z+z*x
    x^4+y^4+z^4=s^4-4*s^2*j+2*j^2+4*s*x*y*z := by ring

theorem cubic (x y z : R) :
    x^3=(x+y+z)*x^2-(x*y+y*z+z*x)*x+x*y*z := by ring

theorem split (x y z : R) :
    x^3+y^3+z^3-3*x*y*z=(x+y+z)*((x+y+z)^2-3*(x*y+y*z+z*x)) := by ring

theorem second_change (x y z r s t l p : R) :
    x*(l*x+p*r)^3+y*(l*y+p*s)^3+z*(l*z+p*t)^3 =
      l^3*(x^4+y^4+z^4)+3*p*l^2*(x^3*r+y^3*s+z^3*t) +
      p^2*(3*l*(x^2*r^2+y^2*s^2+z^2*t^2)+p*(x*r^3+y*s^3+z*t^3)) := by ring

theorem moments (p m v a b c : R) :
    v*(3*v^2+2*m*v*a+m^2*b)-(3*v^3+2*m*p^2)+m^2*(v*b+2*m*c) =
      2*m*(v^2*a+m*v*b+m^2*c-p^2) := by ring

theorem root_gap (x y z : R) :
    (x+y+z)^2-3*(x*y+y*z+z*x) =
      (x-y)^2+(x-y)*(y-z)+(y-z)^2 := by ring

theorem normal_x (a b c v x y z : R) :
    let m := det a b c v
    a^2*H a b c v x y z =
      (a*g a b c v x y z-2*m*x^3)*(a*(b*c*x^2-v^2*y*z)-2*m*x^2) +
      4*m*v*x*(a*y*z-v*x^2)^2 := by
  unfold H g det
  ring

theorem normal_y (a b c v x y z : R) :
    let m := det a b c v
    a^2*H b c a v y z x =
      (a*g a b c v x y z-2*m*x^3)*a*(a*c*y^2-v^2*x*z) -
      2*m*a*z*(a*y*z-v*x^2)^2 := by
  unfold H g det
  ring

theorem trace_diff (a b m r s t : R) :
    a*(b*t-2*m*s^3)-b*(a*t-2*m*r^3)=2*m*(b*r^3-a*s^3) := by ring

theorem plane (x y z : R) :
    x^2-y*z-(y^2-x*z)=(x-y)*(x+y+z) := by ring

theorem plane_cube (x y z r s t : R) :
    x^3*r^3+y^3*s^3+z^3*t^3-3*x*y*z*r*s*t =
      (x*r+y*s+z*t)*((x*r+y*s+z*t)^2-3*(x*r*y*s+y*s*z*t+z*t*x*r)) := by ring

end Syxtek.CohenLenstra.CubeLifts

#print axioms Syxtek.CohenLenstra.CubeLifts.tangent
#print axioms Syxtek.CohenLenstra.CubeLifts.euler
#print axioms Syxtek.CohenLenstra.CubeLifts.dot_cross
#print axioms Syxtek.CohenLenstra.CubeLifts.first_change
#print axioms Syxtek.CohenLenstra.CubeLifts.fourth
#print axioms Syxtek.CohenLenstra.CubeLifts.cubic
#print axioms Syxtek.CohenLenstra.CubeLifts.split
#print axioms Syxtek.CohenLenstra.CubeLifts.second_change
#print axioms Syxtek.CohenLenstra.CubeLifts.moments
#print axioms Syxtek.CohenLenstra.CubeLifts.root_gap
#print axioms Syxtek.CohenLenstra.CubeLifts.normal_x
#print axioms Syxtek.CohenLenstra.CubeLifts.normal_y
#print axioms Syxtek.CohenLenstra.CubeLifts.trace_diff
#print axioms Syxtek.CohenLenstra.CubeLifts.plane
#print axioms Syxtek.CohenLenstra.CubeLifts.plane_cube
