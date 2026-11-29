import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Polynomial certificates for a quadratic class-group construction

The two norm identities give torsion divisors on a genus-three curve.
The Bézout identities check its smoothness and the divisor supports.
-/

namespace Syxtek.CohenLenstra.MixedCurve

variable {R : Type*} [CommRing R]

def F (x : R) : R := 64*x^7 + 196*x^6 + 264*x^5 + 216*x^4 + 120*x^3 + 45*x^2 + 10*x + 1
def A (x : R) : R := 18*x^4 + 20*x^3 + 15*x^2 + 6*x + 1
def B (x : R) : R := -6*x^4 - 8*x^3 - 3*x^2
def V (x : R) : R := 4*x^3 + 6*x^2 + 4*x + 1
def dF (x : R) : R := 448*x^6 + 1176*x^5 + 1320*x^4 + 864*x^3 + 360*x^2 + 90*x + 10

theorem norm_identities (x : R) :
    (x+1)^2 * F x = (A x)^2 + 64*x^9 ∧ (x+1)^2 * F x = (B x)^2 + (V x)^3 := by
  dsimp [A,B,F,V]
  constructor <;> ring

theorem derivative_identity : Polynomial.derivative (F (Polynomial.X : Polynomial R)) =
    dF (Polynomial.X : Polynomial R) := by
  simp [F,dF,Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.C_ofNat]
  ring

theorem smooth_certificate (x : R) :
    (28224*x^5 + 99624*x^4 + 134064*x^3 + 90920*x^2 + 36280*x + 8306) * F x +
      (-4032*x^6 - 15996*x^5 - 25500*x^4 - 22112*x^3 - 12288*x^2 - 4545*x - 821) * dF x = 96 := by
  dsimp [F,dF]
  ring

theorem divisor_certificates (x : R) :
    (-28*x^2 - 26*x - 14) * B x + (-42*x^3 - 32*x^2 - 4*x + 1) * V x = 1 ∧
      (-36*x - 18) * V x + (12*x^2 + 12*x + 5) * (12*x^2 + 12*x + 4) = 2 := by
  dsimp [B,V]
  constructor <;> ring

theorem no_multiple_root {K : Type*} [Field K] [CharZero K] (x : K) (h : F x = 0) : dF x ≠ 0 := by
  intro hz
  have he := smooth_certificate x
  rw [h,hz] at he
  norm_num at he

end Syxtek.CohenLenstra.MixedCurve
