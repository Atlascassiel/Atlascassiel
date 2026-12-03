import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Syxtek.CohenLenstra.RealUnitPlanes

/-- The translated unit has the specified cube norm. -/
theorem shifted_norm {R : Type*} [CommRing R] (u b g t : R)
    (hu : u^2 = (g-b)*u-1) (ht : b*g = t^3-1) :
    (u+b)*(g-b-u+b) = t^3 := by
  linear_combination -hu + ht

/-- Clearing denominators in the trace separates its residue at a prime of t. -/
theorem trace_residue {R : Type*} [CommRing R] (k q t : R) :
    k^2*(t^2+t+1)+q^2*(t-1) = k^2-q^2+t*(k^2*(t+1)+q^2) := by
  ring

/-- Traces of cubes of norm-one units exclude the residue four. -/
theorem trace_five (w : ZMod 5) : w^3-3*w ≠ 4 := by
  revert w
  decide

/-- A simple split root is a cube, while its translate by six is a noncube. -/
theorem split_thirty_one :
    (4 : ZMod 31)^2-12*4+1 = 0 ∧ (2*(4 : ZMod 31)-12 ≠ 0) ∧
    (∃ w : ZMod 31, w^3 = 4) ∧ (∀ w : ZMod 31, w^3 ≠ 10) := by
  decide

/-- The local eighth power detects the first-order translation modulo nine. -/
theorem eighth_shift {R : Type*} [CommRing R] (u b : R)
    (hu : u^2 = -1) (hb : b^2 = 0) : (u+b)^8 = 1-8*u*b := by
  have h2 : (u+b)^2 = -1+2*u*b := by linear_combination hu + hb
  have h4 : (u+b)^4 = 1-4*u*b := by
    calc (u+b)^4 = ((u+b)^2)^2 := by ring
         _ = (-1+2*u*b)^2 := by rw [h2]
         _ = 1-4*u*b := by linear_combination 4*u^2*hb
  calc (u+b)^8 = ((u+b)^4)^2 := by ring
       _ = (1-4*u*b)^2 := by rw [h4]
       _ = 1-8*u*b := by linear_combination 16*u^2*hb

/-- The two descended cubic polynomials have the same polynomial discriminant. -/
theorem cubic_discriminant {R : Type*} [CommRing R] (B b t : R)
    (h : t^3 = 1+b*B+b^2) :
    -4*(-3*t)^3-27*(B+2*b)^2 = -27*(B^2-4) := by
  linear_combination 108*h

/-- Split the plane count according to intersection with the real unit line. -/
theorem plane_partition (q : ℚ) (e : Bool) :
    let c : ℚ := if e then 3 else 1
    (c*q-1)*(c*q-3)/48 =
      (if e then (q-1)/2 else 0) + c^2*(q-1)*(q-3)/48 := by
  cases e
  · simp
  · simp
    ring

end Syxtek.CohenLenstra.RealUnitPlanes
