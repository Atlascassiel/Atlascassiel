module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.DivisorCharacters

theorem lower_vanish {R G : Type*} [Field R] [Fintype G] (h2 : (2 : R) ≠ 0)
    (f χ : G → R) (e : G ≃ G)
    (hf : ∀ x, f (e x) = -f x) (hc : ∀ x, χ (e x) = χ x) :
    ∑ x, f x * χ x = 0 :=
  have h : (∑ x, f x * χ x) = -(∑ x, f x * χ x) :=
    calc
      _ = ∑ x, f (e x) * χ (e x) := (Equiv.sum_comp e (fun x => f x * χ x)).symm
      _ = ∑ x, -(f x * χ x) := Finset.sum_congr rfl (fun x _ =>
        (congrArg₂ (· * ·) (hf x) (hc x)).trans (neg_mul _ _))
      _ = _ := Finset.sum_neg_distrib (fun x => f x * χ x)
  have hh : 2 * (∑ x, f x * χ x) = 0 :=
    (two_mul _).trans ((congrArg (fun t => t + ∑ x, f x * χ x) h).trans (neg_add_cancel _))
  (mul_eq_zero.mp hh).resolve_left h2

variable {R : Type*} [CommRing R] (v a b c x y z s r j : R)

theorem divisor_identity
    (hm : a*b*c-v^3=s*r) (hg : a*x^3+b*y^3+c*z^3-3*v*x*y*z=j*r) :
    r*(j*a*b-s*z^3) = a*b*(a*x^3+b*y^3-3*v*x*y*z)+v^3*z^3 := by
  linear_combination z^3*hm - a*b*hg

theorem reconstruct (l : R)
    (hm : a*b*c-v^3=s*r) (hf : a*b*(a*x^3+b*y^3-3*v*x*y*z)+v^3*z^3=r*l) :
    a*b*(a*x^3+b*y^3+c*z^3-3*v*x*y*z) = r*(l+s*z^3) := by
  linear_combination hf + z^3*hm

theorem last_component
    (h1 : a*x^2-v*y*z=0) (h2 : b*y^2-v*x*z=0)
    (hg : a*x^3+b*y^3+c*z^3-3*v*x*y*z=0) :
    z*(c*z^2-v*x*y)=0 := by
  linear_combination hg - x*h1 - y*h2

theorem top_digit (k : R) (hm : a*b*c-v^3=s*r) :
    a*b*(c+2*s*k*r)-v^3=s*(r*(1+2*a*b*k)) := by
  linear_combination hm

theorem cubic_shift (k : R) :
    a*x^3+b*y^3+(c+2*s*k*r)*z^3-3*v*x*y*z =
    a*x^3+b*y^3+c*z^3-3*v*x*y*z+2*(s*k*r*z^3) := by ring

theorem restricted_determinant (hg : a*x^3+b*y^3+c*z^3-3*v*x*y*z=0) :
    x^3*(a*b*c-v^3) = -x^3*v^3+3*b*c*x*y*z*v-b*c*(b*y^3+c*z^3) := by
  linear_combination b*c*hg

theorem weighted_expansion {ι : Type*} (P : Finset ι) (w χ : ι → R) :
    ∏ p ∈ P, (1 + w p * χ p) =
      ∑ S ∈ P.powerset, (∏ p ∈ S, w p) * (∏ p ∈ S, χ p) :=
  (Finset.prod_one_add (f := fun p => w p * χ p) P).trans
    (Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib))

end Syxtek.CohenLenstra.DivisorCharacters

#print axioms Syxtek.CohenLenstra.DivisorCharacters.lower_vanish
#print axioms Syxtek.CohenLenstra.DivisorCharacters.divisor_identity
#print axioms Syxtek.CohenLenstra.DivisorCharacters.reconstruct
#print axioms Syxtek.CohenLenstra.DivisorCharacters.last_component
#print axioms Syxtek.CohenLenstra.DivisorCharacters.top_digit
#print axioms Syxtek.CohenLenstra.DivisorCharacters.cubic_shift
#print axioms Syxtek.CohenLenstra.DivisorCharacters.restricted_determinant
#print axioms Syxtek.CohenLenstra.DivisorCharacters.weighted_expansion
