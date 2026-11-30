import Mathlib.Tactic.Ring

/-! Algebraic identities for the oriented Shanks cubic attached to a slope. -/

namespace Syxtek.CohenLenstra

/-- Clearing the denominator in the Shanks rotation sends a root to a root. -/
theorem shanks_rotation_polynomial {A : Type*} [CommRing A] (h x : A) :
    -(x+1)^3 - h*(x+1)^2*x + (h+3)*(x+1)*x^2 - x^3 =
      x^3 - h*x^2 - (h+3)*x - 1 := by ring

theorem shanks_polynomial_discriminant {A : Type*} [CommRing A] (h : A) :
    h^2*(h+3)^2 + 4*(h+3)^3 - 4*h^3 - 27 - 18*h*(h+3) =
      (h^2+3*h+9)^2 := by ring

/-- The chosen real-root order gives the positive discriminant square root. -/
theorem shanks_oriented_resolvent {A : Type*} [CommRing A] (t w : A) :
    let h := 3*t-3
    2*h^3 + 9*h*(h+3) + 27 + 3*(1+2*w)*(h^2+3*h+9) =
      54*(t^2-t+1)*(t+w) := by dsimp; ring

/-- An integral identity for the cube of the Kummer generator, before division. -/
theorem shanks_kummer_identity {A : Type*} [CommRing A] (g gbar m r : A)
    (hn : g*gbar = m) (hr : r^3 = 27*m*g) :
    (3*g)^3*gbar = r^3*g := by
  rw [hr, ← hn]
  ring

end Syxtek.CohenLenstra
