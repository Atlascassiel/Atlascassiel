import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace Syxtek.CohenLenstra.SexticFieldReadings

private def quarticInvariant {R : Type*} [CommRing R] (a b c d e : R) : R :=
  12*a*e - 3*b*d + c^2

theorem shear_invariant {R : Type*} [CommRing R] (a b c d e t : R) :
    quarticInvariant a (4*a*t+b) (6*a*t^2+3*b*t+c)
      (4*a*t^3+3*b*t^2+2*c*t+d) (a*t^4+b*t^3+c*t^2+d*t+e) =
    quarticInvariant a b c d e := by
  unfold quarticInvariant
  ring

theorem diagonal_covariance {R : Type*} [CommRing R] (a b c d e u v : R) :
    quarticInvariant (a*u^4) (b*u^3*v) (c*u^2*v^2) (d*u*v^3) (e*v^4) =
      (u*v)^4 * quarticInvariant a b c d e := by
  unfold quarticInvariant
  ring

theorem swap_invariance {R : Type*} [CommRing R] (a b c d e : R) :
    quarticInvariant e d c b a = quarticInvariant a b c d e := by
  unfold quarticInvariant
  ring

theorem axes_of_fourth_term {R : Type*} [CommRing R] (l m x y : R) :
    quarticInvariant (15*x^2) (3*l*y^2) (9*l*x*y) (3*l*x^2) (15*m*y^2) =
      54*(50*m+l^2)*x^2*y^2 := by
  unfold quarticInvariant
  ring

theorem sector_excludes_swap (u v slope : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 12/5) (hv' : v ≤ 12/5) (hs : 3 ≤ slope) :
    (u*v)^3 < (slope^3-1)^2 := by
  have huv : u*v ≤ (12/5 : ℝ)*(12/5) :=
    mul_le_mul hu' hv' hv (by norm_num)
  have hcube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hs 3
  have h26 : (26:ℝ) ≤ slope^3-1 := by linarith
  calc
    (u*v)^3 ≤ ((12/5 : ℝ)*(12/5))^3 := pow_le_pow_left₀ (mul_nonneg hu hv) huv 3
    _ < (26:ℝ)^2 := by norm_num
    _ ≤ (slope^3-1)^2 := pow_le_pow_left₀ (by norm_num) h26 2

end Syxtek.CohenLenstra.SexticFieldReadings
