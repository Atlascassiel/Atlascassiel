module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.QuarticPolar

variable {R : Type*} [CommRing R]

def Q (a b c d x y z v : R) : R :=
  a*b*c*d+3*x*y*z*v-(a*x^3+b*y^3+c*z^3+d*v^3)

def S (h k l m : R) : R := h*(k+l+m)+k*(l+m)+l*m

def C (a b c d x y z v : R) : R :=
  S (a*x^3) (b*y^3) (c*z^3) (d*v^3) - 3*x*y*z*v*(a*b*c*d+x*y*z*v)

def P (b c d x : R) : R := b*c*d-x^3

def U (a x y z v : R) : R := a*x^2-y*z*v

variable (a b c d x y z v : R)

theorem twice_A :
    P (P a c d y) (P a b d z) (P a b c v) (U a x y z v) =
      a*(C a b c d x y z v + Q a b c d x y z v*(a*b*c*d+a*x^3)) := by
  unfold P U C S Q
  ring

theorem twice_W :
    U (P b c d x) (U a x y z v) (U b y x z v) (U c z x y v) (U d v x y z) =
      x*(C a b c d x y z v + Q a b c d x y z v*(x*y*z*v+a*x^3)) := by
  unfold P U C S Q
  ring

theorem image_equation :
    Q (P b c d x) (P a c d y) (P a b d z) (P a b c v)
      (U a x y z v) (U b y x z v) (U c z x y v) (U d v x y z) =
    Q a b c d x y z v * (3*C a b c d x y z v +
      2*(a*b*c*d+3*x*y*z*v)*Q a b c d x y z v-(Q a b c d x y z v)^2) := by
  unfold P U C S Q
  ring

theorem pair_sum :
    S (x*U a x y z v) (y*U b y x z v) (z*U c z x y v) (v*U d v x y z) =
      C a b c d x y z v + 3*x*y*z*v*Q a b c d x y z v := by
  unfold U C S Q
  ring

theorem recover :
    a*P b c d x = y*U b y x z v + z*U c z x y v + v*U d v x y z +
      Q a b c d x y z v := by
  unfold P U Q
  ring

theorem singular_divisors (h k l m : R) :
    (l+h+k)*(m+h+k) = h^2+h*k+k^2+S h k l m := by
  unfold S
  ring

theorem normal_line :
    a*(b*y^2-v*x*z)*(c*z^2-v*x*y)-v*(a*x^2-v*y*z)^2 =
      (a*b*c-v^3)*y^2*z^2-a*v*x*(a*x^3+b*y^3+c*z^3-3*v*x*y*z) := by ring

def odd4 (f : ℕ → Bool) : Bool := f 1 && f 3
def even4 (f : ℕ → Bool) : Bool := f 0 && f 2

theorem odd_sign :
    (odd4 fun v => odd4 fun a => even4 fun b => even4 fun c =>
      odd4 fun x => odd4 fun y => odd4 fun z =>
        (a*x^3+b*y^3+c*z^3+v*x*y*z+1)%4 == (y+z+v*a+b+c)%4) =
        true := by decide +kernel

end Syxtek.CohenLenstra.QuarticPolar

#print axioms Syxtek.CohenLenstra.QuarticPolar.twice_A
#print axioms Syxtek.CohenLenstra.QuarticPolar.twice_W
#print axioms Syxtek.CohenLenstra.QuarticPolar.image_equation
#print axioms Syxtek.CohenLenstra.QuarticPolar.pair_sum
#print axioms Syxtek.CohenLenstra.QuarticPolar.recover
#print axioms Syxtek.CohenLenstra.QuarticPolar.singular_divisors
#print axioms Syxtek.CohenLenstra.QuarticPolar.normal_line
#print axioms Syxtek.CohenLenstra.QuarticPolar.odd_sign
