import Mathlib.Tactic.Ring

/-! Two monic ideal-cube norm equations for the same binary sextic. -/
namespace Syxtek.CohenLenstra.ConductorOnePairFamily

def firstNorm (s v : ℤ) := 4*s^2+4*s*v-v^2
def secondNorm (s v : ℤ) := 6*s*v+5*v^2
def firstTrace (s v : ℤ) := 20*s^3+18*s^2*v-11*s*v^2-39*v^3
def secondTrace (s v : ℤ) := -12*s^3+2*s^2*v+29*s*v^2+45*v^3
def discriminantSize (s v : ℤ) :=
  -144*s^6+48*s^5*v+692*s^4*v^2+1828*s^3*v^3+
  1139*s^2*v^4-810*s*v^5-1525*v^6

/-- The factors of the difference of two cubic norms split into two cubics. -/
theorem split_norm_difference (u v : ℤ) :
    (u^2-2*v^2)^3-(3*u*v+2*v^2)^3 =
      ((u+v)*(u^2+u*v+v^2))*((u-4*v)*(u^2+2*u*v+4*v^2)) := by
  ring

/-- Both raw imaginary coefficients are exactly one. -/
theorem simultaneous_monic_norms (s v : ℤ) :
    firstTrace s v ^ 2 + discriminantSize s v = 4*firstNorm s v ^ 3 ∧
    secondTrace s v ^ 2 + discriminantSize s v = 4*secondNorm s v ^ 3 := by
  unfold firstTrace secondTrace discriminantSize firstNorm secondNorm
  exact ⟨by ring, by ring⟩

def plusNorm (s v : ℤ) := 48*s^2 + 340*s*v + 75*v^2
def minusNorm (s v : ℤ) := 24*s^2 + 14*s*v + 95*v^2
def plusTrace (s v : ℤ) := 3108*s^3 + 1018*s^2*v + 3753*s*v^2 + 9965*v^3
def minusTrace (s v : ℤ) := 600*s^3 - 4*s^2*v - 626*s*v^2 - 2580*v^3
def plusBridge (s v : ℤ) := -12*s^3 - 190*s^2*v - 179*s*v^2 + 5*v^3
def minusBridge (s v : ℤ) := 48*s^3 + 16*s^2*v - 60*s*v^2 - 150*v^3

/-- The other two lines in the plane have generators of fixed imaginary coefficient. -/
theorem remaining_plane_norms (s v : ℤ) :
    plusTrace s v ^ 2 + 253^2 * discriminantSize s v = 4*plusNorm s v ^ 3 ∧
    minusTrace s v ^ 2 + 46^2 * discriminantSize s v = 4*minusNorm s v ^ 3 := by
  unfold plusTrace minusTrace discriminantSize plusNorm minusNorm
  constructor <;> ring

/-- Real and imaginary parts after using w² = -d. -/
def bridgeIdentity (t u z c r k d : ℤ) : Prop :=
  r^3 - 3*r*k^2*d = (t*u-d)*z - (t+u)*c*d ∧
  3*r^2*k - k^3*d = (t*u-d)*c + (t+u)*z

theorem remaining_plane_products (s v : ℤ) :
    bridgeIdentity (firstTrace s v) (secondTrace s v) (plusTrace s v)
        253 (plusBridge s v) 1 (discriminantSize s v) ∧
    bridgeIdentity (firstTrace s v) (-secondTrace s v) (minusTrace s v)
        46 (minusBridge s v) 4 (discriminantSize s v) := by
  unfold bridgeIdentity firstTrace secondTrace plusTrace minusTrace plusBridge minusBridge
    discriminantSize
  constructor <;> constructor <;> ring

end Syxtek.CohenLenstra.ConductorOnePairFamily
