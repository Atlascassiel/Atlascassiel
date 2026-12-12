module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.PairedQuotients

variable {R : Type*} [CommRing R]

/-- Pair the two normal quotients before estimating either one. -/
theorem paired_identity (j t a b z p x y w k l r : R)
    (hk : k*p = t*z*x^2-j*y*w)
    (hl : l*p = z*y^2-a*x*w)
    (hr : r*p = z*w^2-b*x*y) :
    p^2*(j^2*l*r-z^2*k^2) =
    x*(j^2*a*b*x*y*w-j^2*z*(a*w^3+b*y^3)-t^2*z^4*x^3+2*t*j*z^3*x*y*w) := by
  rw [show p^2*(j^2*l*r-z^2*k^2) =
    j^2*(l*p)*(r*p)-z^2*(k*p)^2 by ring, hk, hl, hr]
  ring

/-- A fixed integer divisible by any common divisor of x and j^2. -/
theorem fixed_residue (j t z h k x g : R) (hg : j*g = t*z*(h*x^2+k*z^2)) :
    t^2*k^2*z^6 = (j*g)^2-x^2*h*t^2*z^2*(h*x^2+2*k*z^2) := by
  rw [hg]
  ring

/-- If the first divisor vanishes, the product of the last two quotients
    satisfies another divisibility. -/
theorem zero_dividend (j z p y w l r D : R) [IsDomain R]
    (hj : j ≠ 0) (hd : D = 0)
    (he : D*y*w+j*z*(l*w^2+r*y^2) = j*p*l*r) :
    z ∣ p*l*r := by
  refine ⟨l*w^2+r*y^2, mul_left_cancel₀ hj ?_⟩
  simpa only [hd, zero_mul, zero_add, mul_assoc] using he.symm

/-- The zero-discriminant branch forces an additional square. -/
theorem square_factor (j z k h x l r q : R)
    (hC : h*k*x^2+k^2*z^2+j^2*l*r = 2*j*z*k*q) (hq : l*r = q^2) :
    -h*k*x^2 = (k*z-j*q)^2 := by
  rw [mul_assoc (j^2) l r, hq] at hC
  calc
    _ = (k*z-j*q)^2 + (2*j*z*k*q - (h*k*x^2+k^2*z^2+j^2*q^2)) := by ring
    _ = _ := by rw [hC, sub_self, add_zero]

/-- On either parallel line the squarefree part of l is restricted. -/
theorem line_square (j t z k x l r : R) :
    4*(j*z*k*r)*(j*t*z*l*r*x^2) = (2*j*z*r*x)^2*(t*k*l) := by
  ring

/-- Local cancellation after removing a common factor s of p and x.
    Take q prime dividing s, or q = 1 for the coprime case. -/
theorem local_factor [IsDomain R] (j t a b z s P X y w k l r q H Y W : R)
    (hs : s ≠ 0) (hsq : s = q*H) (hy : z*y = q*Y) (hw : z*w = q*W)
    (hk : k*(s*P) = t*z*(s*X)^2-j*y*w)
    (hl : l*(s*P) = z*y^2-a*(s*X)*w)
    (hr : r*(s*P) = z*w^2-b*(s*X)*y) :
    X*q ∣ z*P^2*(j^2*l*r-z^2*k^2) := by
  refine ⟨X*((2*t*j*z^3-j^2*a*b)*Y*w-t^2*z^5*q*H^2*X^2)
      -j^2*P*(a*r*W+b*l*Y), mul_left_cancel₀ (pow_ne_zero 2 hs) ?_⟩
  linear_combination
    z * paired_identity j t a b z (s*P) (s*X) y w k l r hk hl hr +
    j^2*z*s*X*(a*w*hr+b*y*hl) +
    s^2*X*((2*t*j*z^3-j^2*a*b)*X*w*hy -
            t^2*z^5*X^3*(s+q*H)*hsq - j^2*P*(a*r*hw+b*l*hy))
end Syxtek.CohenLenstra.PairedQuotients

#print axioms Syxtek.CohenLenstra.PairedQuotients.paired_identity
#print axioms Syxtek.CohenLenstra.PairedQuotients.fixed_residue
#print axioms Syxtek.CohenLenstra.PairedQuotients.zero_dividend
#print axioms Syxtek.CohenLenstra.PairedQuotients.square_factor
#print axioms Syxtek.CohenLenstra.PairedQuotients.line_square
#print axioms Syxtek.CohenLenstra.PairedQuotients.local_factor
