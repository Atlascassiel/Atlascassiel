module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

public section

namespace Syxtek.CohenLenstra.DeterminantSieve

open Finset

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The correction for checking exactly a specified set of additional primes. -/
def mixed (F : Finset ι → R) (s : Finset ι) : R :=
  ∑ t ∈ s.powerset, (-1 : R)^t.card * F (s \ t)

theorem product_mixed (f : ι → R) (s : Finset ι) :
    mixed (fun u => ∏ p ∈ u, f p) s = ∏ p ∈ s, (f p - 1) := by
  simpa [mixed] using (Finset.prod_sub f (fun _ => 1) s).symm

theorem mixed_insert (F : Finset ι → R) {s : Finset ι} {a : ι} (ha : a ∉ s) :
    mixed F (insert a s) = mixed (fun u => F (insert a u)) s - mixed F s := by
  simp only [mixed, sum_powerset_insert ha, ← sum_neg_distrib, sub_eq_add_neg, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
  simp [insert_sdiff_of_notMem s hat, insert_sdiff_insert, sdiff_insert_of_notMem ha,
    card_insert_of_notMem hat, pow_succ]

/-- No independence assumption. This includes point counts with changing cutoffs. -/
theorem recover (F : Finset ι → R) (s : Finset ι) :
    ∑ t ∈ s.powerset, mixed F t = F s := by
  induction s using Finset.induction_on generalizing F
  case empty => simp [mixed]
  case insert a s ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib, ← ih (fun u => F (insert a u))]
    refine sum_congr rfl fun t ht => ?_
    rw [mixed_insert F (show a ∉ t from fun h => ha (mem_powerset.mp ht h)), add_sub_cancel]

end Syxtek.CohenLenstra.DeterminantSieve

#print axioms Syxtek.CohenLenstra.DeterminantSieve.product_mixed
#print axioms Syxtek.CohenLenstra.DeterminantSieve.mixed_insert
#print axioms Syxtek.CohenLenstra.DeterminantSieve.recover
