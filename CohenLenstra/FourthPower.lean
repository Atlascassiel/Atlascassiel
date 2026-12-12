module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.FourthPower

variable {R : Type*} [CommRing R]

def g (a b c v x y z : R) := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z
def L (b c v x y z : R) := b*c*x^2-v^2*y*z
def T (a b c v x y z : R) := c*x^3*y^3+b*x^3*z^3+a*y^3*z^3-3*v*(x*y*z)^2

theorem shift (a b c v x y z i j k d : R) :
    g a b c v (x+d*i) (y+d*j) (z+d*k) =
      g a b c v x y z + 3*d*(L b c v x y z*i+L c a v y z x*j+L a b v z x y*k) +
      3*d^2*(L b c v i j k*x+L c a v j k i*y+L a b v k i j*z) +
      d^3*g a b c v i j k := by
  unfold g L
  ring

theorem translate (b c v x y z i j k : R) :
    L b c v (x+3*i) (y+3*j) (z+3*k) =
      L b c v x y z + 3*(L b c v (x+i) (y+j) (z+k)-L b c v x y z-L b c v i j k) +
      9*L b c v i j k := by
  unfold L
  ring

theorem on_plane (x y z : R) :
    x^2-y*z-(y^2-x*z)=(x-y)*(x+y+z) := by ring

theorem move_cube (x i : R) :
    (x+3*i)^3-x^3=9*(i*x^2+3*i^2*x+3*i^3) := by ring

theorem dual (a b c v x y z : R) :
    a*L b c v x y z ^ 2 - v*L c a v y z x*L a b v z x y =
    a*b*c*x*g a b c v x y z -
      (a*b*c-v^3)*(a*x*(c*y^3+b*z^3)+v*y*z*(a*y*z-v*x^2)) := by
  unfold L g
  ring

theorem products (a b c v x y z : R) :
    (a*x^3)*(b*y^3)*(c*z^3)-(v*x*y*z)^3=(a*b*c-v^3)*(x*y*z)^3 := by ring

theorem support (p r s t : R) :
    (1+p^2*r)*(1+p^2*s)*(1+p^2*t)-1 =
      p^2*(r+s+t)+p^4*(r*s+s*t+t*r+p^2*r*s*t) := by ring

theorem change_g (a b c v x y z i j k : R) :
    g (a*(j*k)^3) (b*(i*k)^3) (c*(i*j)^3) (v*(i*j*k)^2) x y z =
      (i*j*k)^3*g a b c v (i*x) (j*y) (k*z) := by
  unfold g
  ring

theorem change_T (a b c v x y z i j k : R) :
    T (a*(j*k)^3) (b*(i*k)^3) (c*(i*j)^3) (v*(i*j*k)^2) x y z =
      T a b c v (i*x) (j*y) (k*z) := by
  unfold T
  ring

theorem change_C (a b c v x y z i j k : R) :
    a*(j*k)^3*(i*x)^3+b*(i*k)^3*(j*y)^3+c*(i*j)^3*(k*z)^3 -
      3*v*(i*j*k)^2*(i*x)*(j*y)*(k*z) =
    (i*j*k)^3*(a*x^3+b*y^3+c*z^3-3*v*x*y*z) := by ring

theorem lift_cube (r s t : R) :
    (r+3*s*t)^3-r^3=9*s*(r^2*t+3*r*s*t^2+3*s^2*t^3) := by ring

theorem lift_unit (r s t : R) :
    (r+3*s*t)^3-r^3-9*s*r^2*t=27*s^2*t^2*(r+s*t) := by ring

end Syxtek.CohenLenstra.FourthPower

#print axioms Syxtek.CohenLenstra.FourthPower.shift
#print axioms Syxtek.CohenLenstra.FourthPower.translate
#print axioms Syxtek.CohenLenstra.FourthPower.on_plane
#print axioms Syxtek.CohenLenstra.FourthPower.move_cube
#print axioms Syxtek.CohenLenstra.FourthPower.dual
#print axioms Syxtek.CohenLenstra.FourthPower.products
#print axioms Syxtek.CohenLenstra.FourthPower.support
#print axioms Syxtek.CohenLenstra.FourthPower.change_g
#print axioms Syxtek.CohenLenstra.FourthPower.change_T
#print axioms Syxtek.CohenLenstra.FourthPower.change_C
#print axioms Syxtek.CohenLenstra.FourthPower.lift_cube
#print axioms Syxtek.CohenLenstra.FourthPower.lift_unit
