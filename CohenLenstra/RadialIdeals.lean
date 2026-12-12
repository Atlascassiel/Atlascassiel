module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.RadialIdeals

/-- Given the two theta sums at reciprocal scales, deleting the origin
    leaves total weight one on all nonzero lattice vectors. -/
theorem theta_mass {ι : Type*} [DecidableEq ι] (z : ι) (f g : ι → ℝ) (m : ℝ)
    (hf : HasSum f (2*m)) (hg : HasSum g m) (fz : f z = 1) (gz : g z = 1) :
    HasSum (fun i => if i = z then (0 : ℝ) else f i - 2*g i) 1 := by
  have h := ((hf.sub hg).sub hg).add (hasSum_ite_eq z (1 : ℝ))
  rw [show 2*m-m-m+1 = 1 by ring] at h
  refine h.congr_fun fun i => ?_
  by_cases hi : i = z <;> simp [hi, fz, gz, two_mul, ← sub_sub]

variable {R : Type*} [CommRing R]

/-- The norm equation for the product of a generator and a conjugate.
    D denotes the signed discriminant. -/
theorem product_norm (w q u v D : R) :
    (w*u-D*q*v)^2 - D*(q*u-w*v)^2 = (w^2-D*q^2)*(u^2-D*v^2) := by
  ring

/-- An integer root of the imaginary-coordinate cubic forces a rational
    trace whenever N + D*s^2 is nonzero. -/
theorem trace_square (T N D s : R) (h : T^2 = 4*N^3+D*(s*(3*N+D*s^2))^2) :
    T^2 = (4*N+D*s^2)*(N+D*s^2)^2 := by
  linear_combination h

/-- Clear the denominator of the trace without choosing a square root. -/
theorem trace_recovery [IsDomain R] (T N D s w : R)
    (ht : T^2 = 4*N^3+D*(s*(3*N+D*s^2))^2)
    (h0 : N+D*s^2 ≠ 0) (hw : w*(N+D*s^2) = T) :
    w^2 = 4*N+D*s^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h0)
  rw [← mul_pow, hw, trace_square T N D s ht]

/-- Trace of the cube of (w + s sqrt D)/2, with denominators cleared. -/
theorem cube_trace (N D w s : R) (h : w^2 = 4*N+D*s^2) :
    w^3+3*D*w*s^2 = 4*w*(N+D*s^2) := by
  linear_combination w*h

/-- The imaginary coordinate of the cube gives the integer test. -/
theorem cube_coordinate (N D w s : R) (h : w^2 = 4*N+D*s^2) :
    3*w^2*s+D*s^3 = 4*s*(3*N+D*s^2) := by
  linear_combination 3*s*h

/-- The imaginary product coordinate uses only the seven integer inputs
    after clearing m. Here a and b are the two row coefficients. -/
theorem row_difference (a b v x y z : R) :
    a*(b*x*z-v*y^2)*y-b*(a*y*z-v*x^2)*x = v*(b*x^3-a*y^3) := by
  ring
end Syxtek.CohenLenstra.RadialIdeals

#print axioms Syxtek.CohenLenstra.RadialIdeals.theta_mass
#print axioms Syxtek.CohenLenstra.RadialIdeals.product_norm
#print axioms Syxtek.CohenLenstra.RadialIdeals.trace_square
#print axioms Syxtek.CohenLenstra.RadialIdeals.trace_recovery
#print axioms Syxtek.CohenLenstra.RadialIdeals.cube_trace
#print axioms Syxtek.CohenLenstra.RadialIdeals.cube_coordinate
#print axioms Syxtek.CohenLenstra.RadialIdeals.row_difference
