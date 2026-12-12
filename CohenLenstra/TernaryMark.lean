module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.TernaryMark

variable {R : Type*} [CommRing R]

theorem shared (a b c v x y z : R) :
    let m := a*b*c-9*v^3
    let s := c*y^3+b*z^3
    let p := x*y*z
    let g := b*c*x^3-3*v^2*p
    (3*a*s+27*g)^2-12*m*(3*a*y^3*z^3+27*(x^3*s-3*v*p^2)) =
      9*a^2*(c*y^3-b*z^3)^2 +
      81*(4*a*v^3*(y*z)^3+2*a*s*g+9*g^2-4*m*(x^3*s-3*v*p^2)) := by ring

theorem discriminant (r s t v m : R) :
    (v*s+2*m*t)^2 - 4*t - v^2*(s^2-4*r*t) =
    4*t*(v^2*r+m*v*s+m^2*t-1) := by ring

theorem trace (r s t v m : R) :
    v*(3*v^2+2*m*v*r+m^2*s)-(3*v^3+2*m)+m^2*(v*s+2*m*t) =
      2*m*(v^2*r+m*v*s+m^2*t-1) := by ring

theorem lift_cube (t j : R) :
    (1+t*j)^3-1-3*t*j=t^2*j^2*(3+t*j) := by ring

theorem phase (b c t j : R) :
    b*(1+t*j)^2+c-(b+c+t*j*(b-c))*(1+t*j) = t^2*j^2*c := by ring

def passes (a b c : ℕ) : Bool :=
  (a==0 && b==2 && c==2) || (a==2 && b==0 && c==2) || (a==2 && b==2 && c==0)
  || (a==1 && b==1 && c==2) || (a==1 && b==2 && c==1) || (a==2 && b==1 && c==1)

theorem unit_patterns : ∀ a b c : Fin 3,
    let x := a.val
    let y := b.val
    let z := c.val
    (x+y+z)%3 = 1 →
    (((x*y+x*z+y*z)^2+2*x*y*z)%3 ≠ 0 ↔ passes x y z = true) ∧
    (((x*y+x*z+y*z)^2+2*x*y*z)%3 = 0 → x*y*z = 0) := by decide

theorem shift_u (v x y z b c m t : R) :
    v*b*c*((x+m*t)^3-x^3)-(3*v^3+2*m)*m*t*y*z =
      3*v*m*t*(b*c*x^2-v^2*y*z)+m^2*t*(-2*y*z+3*v*b*c*x*t+v*b*c*m*t^2) := by ring

theorem integral_slope (a b c v x y z : R) :
    v*(b*c*x^2-v^2*y*z) =
      (a*b*c-v^3)*y*z-b*c*(a*y*z-v*x^2) := by ring

theorem slope_square (a b c v x y z : R) :
    let m := a*b*c-v^3
    let g := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z
    2*(b*c*x^2-v^2*y*z)^2 =
      x*(c*(b*g-2*m*y^3)+b*(c*g-2*m*z^3))+
        2*v^2*(b*x*z-v*y^2)*(c*x*y-v*z^2) := by ring

theorem recover (a b c v x y z : R) :
    let m := a*b*c-v^3
    let g := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z
    b*c*(a*g-2*m*x^3)+a*c*(b*g-2*m*y^3)+a*b*(c*g-2*m*z^3)
      -3*v^2*(v*g-2*m*x*y*z)=m*g := by ring

theorem trace_change (q m x b c v y z h d : R) :
    q*(b*c*((x+m*h)^3-x^3)-3*v^2*m*h*y*z) - 2*d*m*((x+m*h)^3-x^3) =
    3*q*m*h*(b*c*x^2-v^2*y*z) +
      m^2*(q*b*c*(3*x*h^2+m*h^3)-2*d*(3*x^2*h+3*m*x*h^2+m^2*h^3)) := by ring

theorem norm_change (w r y t : R) :
    (w+r)^2-4*(y+t)^3-(w^2-4*y^3) =
      2*w*r+r^2-4*t*(3*y^2+3*y*t+t^2) := by ring

theorem divided (k x : ℕ) (h : 3*k ≤ 3*x+1) : k ≤ x := by omega

theorem square_bound (k x : ℕ) (h : 2*k ≤ 2*x+1) : k ≤ x := by omega

theorem dual (a b c v x y z : R) :
    let m := a*b*c-v^3
    let g := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z
    a*(b*c*x^2-v^2*y*z)^2-v*(a*c*y^2-v^2*x*z)*(a*b*z^2-v^2*x*y) =
      a*b*c*x*g-m*(a*x*(c*y^3+b*z^3)+v*y*z*(a*y*z-v*x^2)) := by ring

theorem lift_product (p x y z : R) :
    (1+p*x)*(1+p*y)*(1+p*z)-(3+p*x+p*y+p*z)+2 =
      p^2*(x*y+y*z+x*z+p*x*y*z) := by ring

theorem sharp (m t : R) :
    let z := 1+m*t
    let s := 2*(1+m)+z^3
    let u := 1+m+2*z^3
    s^2-6*z*s-4*m*u+3*z^2*(4*(1+m)-1) =
      m^4*t^3*(t*z^2-4*(1-2*t-m*t^2)) := by ring

end Syxtek.CohenLenstra.TernaryMark

#print axioms Syxtek.CohenLenstra.TernaryMark.shared
#print axioms Syxtek.CohenLenstra.TernaryMark.discriminant
#print axioms Syxtek.CohenLenstra.TernaryMark.trace
#print axioms Syxtek.CohenLenstra.TernaryMark.lift_cube
#print axioms Syxtek.CohenLenstra.TernaryMark.phase
#print axioms Syxtek.CohenLenstra.TernaryMark.unit_patterns
#print axioms Syxtek.CohenLenstra.TernaryMark.shift_u
#print axioms Syxtek.CohenLenstra.TernaryMark.integral_slope
#print axioms Syxtek.CohenLenstra.TernaryMark.slope_square
#print axioms Syxtek.CohenLenstra.TernaryMark.recover
#print axioms Syxtek.CohenLenstra.TernaryMark.trace_change
#print axioms Syxtek.CohenLenstra.TernaryMark.norm_change
#print axioms Syxtek.CohenLenstra.TernaryMark.divided
#print axioms Syxtek.CohenLenstra.TernaryMark.square_bound
#print axioms Syxtek.CohenLenstra.TernaryMark.dual
#print axioms Syxtek.CohenLenstra.TernaryMark.lift_product
#print axioms Syxtek.CohenLenstra.TernaryMark.sharp
