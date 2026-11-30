import Mathlib.Algebra.Polynomial.Roots

/-! # The integral interpolation bound used for mirror special values -/

namespace Syxtek.CohenLenstra

open Polynomial
open scoped BigOperators Polynomial

/-- Distinct nodes need no unit separation for their monic factors to divide
an integral polynomial that vanishes at all the nodes. -/
theorem nodal_factors_dvd {R : Type*} [CommRing R] [IsDomain R]
    (nodes : Finset R) (P : R[X]) (zeros : ∀ a ∈ nodes, P.eval a = 0) :
    (∏ a ∈ nodes, (X - C a)) ∣ P := by
  classical
  induction nodes using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a nodes ha ih =>
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (zeros a (Finset.mem_insert_self a nodes))
    have rest (b : R) (hb : b ∈ nodes) : Q.eval b = 0 := by
      have eq := zeros b (Finset.mem_insert_of_mem hb)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at eq
      exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (fun h => ha (h ▸ hb)))
    obtain ⟨S, hS⟩ := ih Q rest
    refine ⟨S, ?_⟩
    rw [hQ, hS, Finset.prod_insert ha, mul_assoc]

/-- Agreement at the nodes fixes every other integral evaluation modulo the
product of its differences from the nodes. -/
theorem integral_interpolation_congruence {R : Type*} [CommRing R] [IsDomain R]
    (nodes : Finset R) (P Q : R[X]) (equal : ∀ a ∈ nodes, P.eval a = Q.eval a)
    (b : R) : (∏ a ∈ nodes, (b-a)) ∣ P.eval b - Q.eval b := by
  have hd := nodal_factors_dvd nodes (P-Q) (by
    intro a ha
    rw [eval_sub, equal a ha, sub_self])
  obtain ⟨S, hS⟩ := hd
  refine ⟨S.eval b, ?_⟩
  rw [← eval_sub, hS, eval_mul, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

end Syxtek.CohenLenstra
