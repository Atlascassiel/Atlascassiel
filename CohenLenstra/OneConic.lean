module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.OneConic

variable {R : Type*} [CommRing R]

def discr (h x y z : R) := x^2-4*h*y*z

def polar (h a b c x y z : R) := a*x-2*h*(b*z+c*y)

theorem scalar_shift (h u v w x y z a k : R) :
    discr h (x+a*k*u) (y+a*k*v) (z+a*k*w) =
    discr h x y z + 2*a*k*polar h x y z u v w + a^2*k^2*discr h u v w := by
  unfold discr polar
  ring

theorem same_shift (h u v w x y z X Y Z a b : R)
    (he : b*polar h u v w x y z = a*polar h u v w X Y Z) :
    polar h u v w (b*x-a*X) (b*y-a*Y) (b*z-a*Z) = 0 := by
  unfold polar at *
  linear_combination he

theorem same_value (h x y z X Y Z a b : R)
    (he : b^2*discr h x y z = a^2*discr h X Y Z) :
    2*b*polar h (b*x-a*X) (b*y-a*Y) (b*z-a*Z) x y z =
      discr h (b*x-a*X) (b*y-a*Y) (b*z-a*Z) := by
  unfold discr polar at *
  linear_combination he

theorem root_pair (q s z u v k : R) (hs : 2*s = -q*(u+v)) (hz : z = q*u*v) :
    z+2*k*s+k^2*q = q*(k-u)*(k-v) := by
  linear_combination hz + k*hs

theorem conjugate_pair (d x y k : R) :
    k^2-2*x*k+(x^2-d*y^2) = (k-x)^2-d*y^2 := by ring

theorem norm_product (d x y u v : R) :
    (x^2-d*y^2)*(u^2-d*v^2) = (x*u+d*y*v)^2-d*(x*v+y*u)^2 := by ring

theorem normal_coordinates (a b c d e x y z : R)
    (hx : a*x+b*y+d*z = 0) (hy : b*x+c*y+e*z = 0) :
    (a*c-b^2)*x = (b*e-c*d)*z := by
  linear_combination c*hx - b*hy

theorem norm_character (x : R) (k : ℕ) :
    (x^((2*k+1)+1))^k = x^(2*k*(k+1)) := by
  rw [← pow_mul]
  exact congrArg (fun n : ℕ => x^n) (show (2*k+1+1)*k = 2*k*(k+1) by ring)

end Syxtek.CohenLenstra.OneConic

#print axioms Syxtek.CohenLenstra.OneConic.scalar_shift
#print axioms Syxtek.CohenLenstra.OneConic.same_shift
#print axioms Syxtek.CohenLenstra.OneConic.same_value
#print axioms Syxtek.CohenLenstra.OneConic.root_pair
#print axioms Syxtek.CohenLenstra.OneConic.conjugate_pair
#print axioms Syxtek.CohenLenstra.OneConic.norm_product
#print axioms Syxtek.CohenLenstra.OneConic.normal_coordinates
#print axioms Syxtek.CohenLenstra.OneConic.norm_character
