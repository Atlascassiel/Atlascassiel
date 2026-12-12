module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.CompactLattices

/-- e and c are the valuations of the determinant and auxiliary content.
    j selects a simple odd prime from the direction modulus. -/
theorem content (e c j : ℕ) (h : 6*c ≤ 4*e+3)
    (hs : j = 0 ∨ (j = 1 ∧ e = 1 ∧ 6*c ≤ 4*e+1)) :
    j+c ≤ e := by
  omega

/-- T is the dual length multiplied by B². The second alternative is the
    scaled fourth-ideal estimate when the pairing vanishes. -/
theorem dual_lower (u C L D H R T : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hC : 0 < C) (hL : 1 ≤ L)
    (hD : 0 < D) (hDC : D ≤ C) (hR : 0 ≤ R) (hRD : R ≤ D)
    (hT : 0 ≤ T) (hn : D*u ≤ 2*C*H^2)
    (hw : 1 ≤ 3*C*T ∨ H^2*u ≤ 4*L^2*R^2*T^2) :
    u ≤ 3*C*L*T := by
  have hl : 0 ≤ L := le_trans zero_le_one hL
  rcases hw with h | h
  · exact hu1.trans (h.trans (by
      calc 3*C*T = 3*C*1*T := by ring
           _ ≤ 3*C*L*T := by gcongr))
  have hsq : D*u^2 ≤ D*(3*C*L*T)^2 := by
    calc
      _ = D*u*u := by ring
      _ ≤ 2*C*H^2*u := by gcongr
      _ = 2*C*(H^2*u) := by ring
      _ ≤ 2*C*(4*L^2*R^2*T^2) := by gcongr
      _ = 8*C*L^2*T^2*R*R := by ring
      _ ≤ 9*C*L^2*T^2*C*D := by gcongr <;> linarith
      _ = _ := by ring
  have hi := (mul_le_mul_iff_right₀ hD).mp hsq
  nlinarith only [hi, hu, show 0 ≤ 3*C*L*T by positivity]

variable {S : Type*} [CommRing S]

theorem minor_relation (x y z a b c : S) :
    x*(y*c-z*b)+y*(z*a-x*c)+z*(x*b-y*a) = 0 := by
  ring

theorem zero_sum_cube (x y z : S) (h : x+y+z = 0) :
    x^3+y^3+z^3 = 3*x*y*z := by
  linear_combination (x^2+y^2+z^2-x*y-y*z-z*x)*h

/-- A repeated class gives a relation among three generating elements. -/
theorem hesse (x y z i j k a b c v t : S) (hs : x*i+y*j+z*k = 0)
    (ha : a = t*x^3) (hb : b = t*y^3) (hc : c = t*z^3)
    (hv : v = t*x*y*z) :
    a*i^3+b*j^3+c*k^3 = 3*v*i*j*k := by
  rw [ha, hb, hc, hv]
  linear_combination t * zero_sum_cube (x*i) (y*j) (z*k) hs

/-- For one class the same vector of minors annihilates the auxiliary
    triple. Conjugate coordinates are a,b,c. -/
theorem minor_normal (x y z a b c : S) :
    (y*c-z*b)*(y*z*a^2-b*c*x^2) +
    (z*a-x*c)*(z*x*b^2-c*a*y^2) +
    (x*b-y*a)*(x*y*c^2-a*b*z^2) = 0 := by
  ring

end Syxtek.CohenLenstra.CompactLattices

#print axioms Syxtek.CohenLenstra.CompactLattices.content
#print axioms Syxtek.CohenLenstra.CompactLattices.dual_lower
#print axioms Syxtek.CohenLenstra.CompactLattices.minor_relation
#print axioms Syxtek.CohenLenstra.CompactLattices.zero_sum_cube
#print axioms Syxtek.CohenLenstra.CompactLattices.hesse
#print axioms Syxtek.CohenLenstra.CompactLattices.minor_normal
