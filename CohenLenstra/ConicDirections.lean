module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.ConicDirections

/-- A translated product preserves an odd root when a string of shifts leaves
    the set of roots of odd multiplicity. -/
theorem parity_change {F : Type*} [AddMonoid F] (odd : F → Prop)
    (x h : F) (n : ℕ) (hx : odd x) (hn : ¬ odd (x + n • h)) :
    ¬ (∀ y, odd y ↔ odd (y+h)) :=
  fun H => hn (Nat.rec (motive := fun k => odd (x+k • h))
    (by simpa using hx)
    (fun k ih => by simpa only [succ_nsmul, ← add_assoc] using (H _).mp ih) n)

variable {S : Type*} [CommRing S]

theorem tangent_test (h a b c x y z : S) :
    (a*x-2*h*(b*z+c*y))^2 - (a^2-4*h*b*c)*(x^2-4*h*y*z) =
    4*h*(h*(b*z-c*y)^2-(c*x-a*z)*(a*y-b*x)) := by ring

theorem shift (h a b c x y z t : S) :
    (x+a*t)^2-4*h*(y+b*t)*(z+c*t) =
    (a^2-4*h*b*c)*t^2+2*(a*x-2*h*(b*z+c*y))*t+(x^2-4*h*y*z) := by ring

theorem normalized_conic (h x y z l : S) :
    (2*y*l+x)^2-(x^2-4*h*y*z) = 4*y*(y*l^2+x*l+h*z) := by ring

theorem common_root (h a b c x y z l : S)
    (hu : b*l^2+a*l+h*c = 0) (hw : y*l^2+x*l+h*z = 0) :
    h*(h*(b*z-c*y)^2-(c*x-a*z)*(a*y-b*x)) = 0 := by
  linear_combination ((h*(b*z-c*y)+l*(a*y-b*x))*b+(a*y-b*x)*a)*hw -
    ((h*(b*z-c*y)+l*(a*y-b*x))*y+(a*y-b*x)*x)*hu

theorem conic_cube (a b v x y z : S) :
    v*(a*y^3-b*x^3) = b*x*(a*y*z-v*x^2)-a*y*(b*x*z-v*y^2) := by ring

theorem conic_perp (h a b c x y z l : S)
    (hl : y*l^2+x*l+h*z = 0) (hu : b*l^2+a*l+h*c = 0) :
    h*(b*z-c*y) = l*(a*y-b*x) := by
  linear_combination b*hl - y*hu

theorem translate_discriminant (a b c t : S) :
    (b+a*t)^2-a*(c+2*b*t+a*t^2) = b^2-a*c := by ring

theorem row_defect (a b v x y z : S) (h : a*y*z = v*x^2) :
    x^2*(b*x*z-v*y^2) = z*(b*x^3-a*y^3) := by
  linear_combination y^2*h

theorem reciprocal_defects (a b c v x y z : S)
    (h : a*y*z = v*x^2) (hm : a*b*c = v^3) :
    v*((b*x*z)*(c*x*y)-(v*y^2)*(v*z^2)) = 0 := by
  linear_combination -(b*c*y*z)*h + (y*z)^2*hm

end Syxtek.CohenLenstra.ConicDirections

#print axioms Syxtek.CohenLenstra.ConicDirections.parity_change
#print axioms Syxtek.CohenLenstra.ConicDirections.tangent_test
#print axioms Syxtek.CohenLenstra.ConicDirections.shift
#print axioms Syxtek.CohenLenstra.ConicDirections.normalized_conic
#print axioms Syxtek.CohenLenstra.ConicDirections.common_root
#print axioms Syxtek.CohenLenstra.ConicDirections.conic_cube
#print axioms Syxtek.CohenLenstra.ConicDirections.conic_perp
#print axioms Syxtek.CohenLenstra.ConicDirections.translate_discriminant
#print axioms Syxtek.CohenLenstra.ConicDirections.row_defect
#print axioms Syxtek.CohenLenstra.ConicDirections.reciprocal_defects
