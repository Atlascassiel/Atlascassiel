module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.MiddlePhases

variable {R : Type*} [CommRing R]

/-- Write d = 2r and y = Y/r for the ramified part r of one row. -/
theorem compatibility [IsDomain R] (d y v u q w n b a l L k : R) (hd : d ≠ 0)
    (hu : d*a = v*b-u) (hl : l = b+d*L)
    (hw : w = q*l+d*y*k) (hn : v*w = d*y*n+u*q) :
    q*(a+v*L) = y*(n-v*k) := by
  apply mul_left_cancel₀ hd
  linear_combination q*hu - v*q*hl - v*hw + hn

def digit (s t n a v L k : R) := s*n+t*a+v*(t*L-s*k)

/-- The phase digit recovers the middle coefficient along the row. -/
theorem digit_y (s t q y n a v L k : R)
    (hb : s*q+t*y = 1) (hc : q*(a+v*L) = y*(n-v*k)) :
    y*digit s t n a v L k = a+v*L := by
  unfold digit
  linear_combination (a+v*L)*hb - s*hc

/-- The same digit multiplied by the row coefficient gives n modulo v. -/
theorem digit_q (s t q y n a v L k : R)
    (hb : s*q+t*y = 1) (hc : q*(a+v*L) = y*(n-v*k)) :
    q*digit s t n a v L k = n-v*k := by
  unfold digit
  linear_combination (n-v*k)*hb + t*hc

/-- The unshifted digit gives the exact normalized middle coefficient. -/
theorem recover (d y v u b a l L h : R)
    (hu : d*a = v*b-u) (hl : l = b+d*L) (hy : y*h = a+v*L) :
    v*l = u+d*y*h := by
  linear_combination v*hl - hu - d*hy

/-- Separate the shared primes in W. Only q*W must be invertible modulo V. -/
theorem coprime_shift (q W V b s i o n k : R)
    (hd : q*(b+W*s) = n-V*W*k) (hi : i*q*W = 1+V*o) :
    V ∣ s-i*(n-q*b) := by
  refine ⟨-(o*s+i*W*k), ?_⟩
  linear_combination i*hd - s*hi

/-- The shifted dual congruence has coefficients given by the other two rows. -/
theorem dual_shift (V W d t q a b i K u r H : R)
    (hm : d*t = q*a*b-(V*W)^3)
    (hi : q*W*i-K = V*H) (hr : r = V*u-d*i) :
    t*W*r+a*b*K = V*(t*W*u+V^2*W^4*i-a*b*H) := by
  linear_combination t*W*hr - W*i*hm - a*b*hi
end Syxtek.CohenLenstra.MiddlePhases

#print axioms Syxtek.CohenLenstra.MiddlePhases.compatibility
#print axioms Syxtek.CohenLenstra.MiddlePhases.digit_y
#print axioms Syxtek.CohenLenstra.MiddlePhases.digit_q
#print axioms Syxtek.CohenLenstra.MiddlePhases.recover
#print axioms Syxtek.CohenLenstra.MiddlePhases.coprime_shift
#print axioms Syxtek.CohenLenstra.MiddlePhases.dual_shift
