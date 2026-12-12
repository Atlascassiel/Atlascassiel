import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Trace equations and the derivative of the projective slope. -/

namespace Syxtek.SlopeChart

variable {R : Type*} [CommRing R]

def m (a b c v : R) := a*b*c-v^3

def g (a b c v x y z : R) := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z

def F (a b c v x y z : R) :=
  g a b c v x y z ^ 2 - 4*m a b c v*(c*x^3*y^3+b*x^3*z^3+a*y^3*z^3-3*v*(x*y*z)^2)

def t (a b c v x y z : R) := a*g a b c v x y z-2*m a b c v*x^3

def u (a b c v x y z : R) := v*g a b c v x y z-2*m a b c v*x*y*z

theorem constant (a b c v x y z : R) :
    let i := t a b c v x y z
    let j := t b c a v y z x
    let k := t c a b v z x y
    let l := u a b c v x y z
    i*j*k-l^3=(3*v^2*l-a*b*k-b*c*i-a*c*j)*F a b c v x y z := by
  unfold t u F g m
  ring

theorem linear (a b c v x y z : R) :
    let i := t a b c v x y z
    let j := t b c a v y z x
    let k := t c a b v z x y
    let l := u a b c v x y z
    a*j*k+b*i*k+c*i*j-3*v*l^2= -(m a b c v)*F a b c v x y z := by
  unfold t u F g m
  ring

theorem curvature (a b c v x y : R) :
    let A := a*x^2-v*y
    let B := b*y^2-v*x
    a*x*B^2+b*y*A^2+v*A*B =
    x*y*(a*b*(a*x^3+b*y^3+c-3*v*x*y)-m a b c v) := by
  unfold m
  ring

theorem ratio [IsDomain R] (x y : R) (hy : y ≠ 0)
    (h2 : x^2 = y^2) (h3 : x^3 = y^3) : x = y := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hy)
  rw [← h2, ← pow_succ', h3, h2, pow_succ']

end Syxtek.SlopeChart

#print axioms Syxtek.SlopeChart.constant
#print axioms Syxtek.SlopeChart.linear
#print axioms Syxtek.SlopeChart.curvature
#print axioms Syxtek.SlopeChart.ratio
