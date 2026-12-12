import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Algebra for the signed local sum at primes greater than three. -/

namespace Syxtek.ExtraDigit

variable {R : Type*} [CommRing R]

def u (a v x y z : R) := a*x^2-v*y*z

def C (a b c v x y z : R) := a*x^3+b*y^3+c*z^3-3*v*x*y*z

def K (a b c v x y z : R) :=
  (a*x^3)^2+(b*y^3)^2+(c*z^3)^2-
  3*v*x*y*z*(a*x^3+b*y^3+c*z^3)+6*(v*x*y*z)^2

theorem row (a b c v x y z : R) :
    a*u b v y z x*u c v z x y-v*(u a v x y z)^2 =
    (a*b*c-v^3)*(y*z)^2-a*v*x*C a b c v x y z := by
  unfold u C
  ring

theorem slope (a b c v x y z : R) :
    b*c*(u a v x y z)^2-v^2*u b v y z x*u c v z x y =
    (a*b*c-v^3)*(a*x^4-2*v*x^2*y*z)+v^3*x*C a b c v x y z := by
  unfold u C
  ring

theorem recover (a b c v x y z : R) :
    let i := u a v x y z
    let j := u b v y z x
    let k := u c v z x y
    b*c*i^3+a*c*j^3+a*b*k^3-3*v^2*i*j*k =
    (a*b*c-v^3)*K a b c v x y z+v^3*(C a b c v x y z)^2 := by
  unfold u K C
  ring

theorem trace_row (a b c v x y z : R) :
    a*K a b c v x y z-2*(u a v x y z)^3 =
    -2*(a*b*c-v^3)*(y*z)^3+a*(b*y^3+c*z^3-a*x^3)*C a b c v x y z := by
  unfold u K C
  ring

theorem normal (a v x y z : R) :
    -2*(y*z)^3*(a*(a*x^4-2*v*x^2*y*z)-2*(u a v x y z)^2)+
    4*v*u a v x y z*(y*z)^4 = a^2*(2*(x*y*z)^3*x) := by
  unfold u
  ring

theorem other (a b c v x y z : R) :
    -2*(x*z)^3*(a*x^4-2*v*x^2*y*z)-2*(x*z)^4*u c v z x y =
    b*(2*(x*y*z)^3*x)-2*x*(x*z)^3*C a b c v x y z := by
  unfold u C
  ring

theorem phase (a b c v x y z h i j k : R) (zero : C a b c v x y z = 0) :
    C a b c v (x+h*i) (y+h*j) (z+h*k) =
    3*h*(u a v x y z*i+u b v y z x*j+u c v z x y*k)+
    3*h^2*(x*u a v i j k+y*u b v j k i+z*u c v k i j)+h^3*C a b c v i j k := by
  unfold u C at *
  linear_combination zero

end Syxtek.ExtraDigit

#print axioms Syxtek.ExtraDigit.row
#print axioms Syxtek.ExtraDigit.slope
#print axioms Syxtek.ExtraDigit.recover
#print axioms Syxtek.ExtraDigit.trace_row
#print axioms Syxtek.ExtraDigit.normal
#print axioms Syxtek.ExtraDigit.other
#print axioms Syxtek.ExtraDigit.phase
