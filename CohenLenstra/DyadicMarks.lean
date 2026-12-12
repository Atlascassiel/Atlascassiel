module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.DyadicMarks

theorem seven_signs (x y z : ℤ) (h : x = -1 ∨ y = -1 ∨ z = -1) :
    x+y+z+x*y+x*z+y*z+x*y*z = -1 := by
  rcases h with rfl | rfl | rfl <;> ring

theorem remove_average {R : Type*} [CommRing R] (first rest mass : R)
    (h : first+rest=0) :
    (7*first-7*mass)+(7*rest+7*mass)=0 := by
  linear_combination 7*h

theorem discriminant_square {R : Type*} [CommRing R] (v A S T P : R) :
    S^2-6*v^2*P*S-4*(A-v^3)*T+3*v*P^2*(4*A-v^3) =
      (S-3*v^2*P)^2 - 4*(A-v^3)*(T-3*v*P^2) := by ring

theorem odd_product (p q r : ℤ) :
    (2*p+1)*(2*q+1)*(2*r+1)-((2*p+1)+(2*q+1)+(2*r+1)-2) =
      4*(p*q+p*r+q*r+2*p*q*r) := by ring

theorem content_bound (e t : ℕ) (ex : e ≠ 1 ∨ t = 0)
    (ram : 4*e+2 ≤ 6*t → 2*t ≤ e+1) : 3*t ≤ 2*e := by omega

theorem dyadic_split {R : Type*} [CommRing R] (e0 e1 m s r : R) :
    7*(e0+e1) = (7*e0-7*m*s)+(7*e1+m*(r-s)) + m*(8*s-r) := by ring

theorem even_coefficients (a b c v : ℤ) :
    (2*a)*(2*b)*(2*c)-(2*v)^3 = 8*(a*b*c-v^3) := by ring

def four (p : ℕ → Bool) : Bool := p 0 && p 1 && p 2 && p 3

def localTest (v a b c x y z : ℕ) : Bool :=
  let P := x*y*z
  let S := x^3*b*c+y^3*a*c+z^3*a*b
  let T := x^3*y^3*c+x^3*z^3*b+y^3*z^3*a
  let H := (S+v^2*P)%4
  let D := (H^2+4*(v^3+3*a*b*c)*(T+v*P^2))%16
  let row := fun (k A : ℕ) => A%2==1 || (k%2==D%2 && (D%2==1 || A%4==2))
  (D%4==1 || D==8 || D==12) &&
    row a (a*y*z+3*v*x^2) && row b (b*x*z+3*v*y^2) && row c (c*x*y+3*v*z^2)

def tableTest (v a b c x y z : ℕ) : Bool :=
  let X := x%2
  let Y := y%2
  let Z := z%2
  if v%2==0 then (x+y+z)%2==1
  else if b%2==1 then (Z==1 && X*Y==0) || (Z==0 && X*Y==1 && c%4==2)
  else if a%2==1 && X==0 then Y*Z==1 && (x+y+z+v*a+b+c)%4==1
  else X*Y*Z==1 || (X==0 && Y*Z==1 && a%4==2) ||
    (Y==0 && X*Z==1 && b%4==2) || (Z==0 && X*Y==1 && c%4==2)

def compareTable (v a b c : ℕ) : Bool :=
  if a%2 < b%2 || b%2 < c%2 || (a*b*c+v)%2==0 then true else
  four fun x => four fun y => four fun z =>
    localTest v a b c x y z == tableTest v a b c x y z

set_option maxHeartbeats 2000000 in
theorem full_table :
    (four fun v => four fun a => four fun b => four fun c => compareTable v a b c) =
      true := by decide +kernel

end Syxtek.CohenLenstra.DyadicMarks

#print axioms Syxtek.CohenLenstra.DyadicMarks.seven_signs
#print axioms Syxtek.CohenLenstra.DyadicMarks.remove_average
#print axioms Syxtek.CohenLenstra.DyadicMarks.discriminant_square
#print axioms Syxtek.CohenLenstra.DyadicMarks.odd_product
#print axioms Syxtek.CohenLenstra.DyadicMarks.content_bound
#print axioms Syxtek.CohenLenstra.DyadicMarks.dyadic_split
#print axioms Syxtek.CohenLenstra.DyadicMarks.even_coefficients
#print axioms Syxtek.CohenLenstra.DyadicMarks.full_table
