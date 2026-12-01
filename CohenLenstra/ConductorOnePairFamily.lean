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

end Syxtek.CohenLenstra.ConductorOnePairFamily
