import CohenLenstra.TorsionCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the number of isomorphisms from a finite abelian p-group

For each surjection, apply a polynomial to the number of elements of its
kernel killed by p. Odd degrees give lower bounds and even degrees upper
bounds for the number of isomorphisms. The inequalities are pointwise and
therefore apply to any finite discriminant sample.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def kernelWeight (p m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * ∏ i ∈ Finset.range m,
    ((t - (p : ℝ) ^ (i + 1)) / ((p : ℝ) ^ (i + 1) - 1))

private lemma real_one_lt_prime (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma kernelWeight_one (p m : ℕ) [Fact p.Prime] : kernelWeight p m 1 = 1 := by
  have factor (i : ℕ) : (1 - (p : ℝ) ^ (i + 1)) / ((p : ℝ) ^ (i + 1) - 1) = -1 := by
    have hp := one_lt_pow₀ (real_one_lt_prime p) (Nat.succ_ne_zero i)
    apply (div_eq_iff (sub_ne_zero.mpr hp.ne')).2
    rw [neg_one_mul, neg_sub]
  simp [kernelWeight, factor, ← mul_pow]

private lemma unsigned_nonneg (p m r : ℕ) [Fact p.Prime] (hr : 0 < r) :
    0 ≤ ∏ i ∈ Finset.range m,
      (((p : ℝ) ^ r - (p : ℝ) ^ (i + 1)) / ((p : ℝ) ^ (i + 1) - 1)) := by
  by_cases h : r ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hk : k ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [Finset.prod_eq_zero hk (by simp)]
  · apply Finset.prod_nonneg
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hpow := pow_le_pow_right₀ (real_one_lt_prime p).le (show i + 1 ≤ r by omega)
    have hp := one_lt_pow₀ (real_one_lt_prime p) (Nat.succ_ne_zero i)
    exact div_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hp.le)

lemma kernelWeight_bounds (p m r : ℕ) [Fact p.Prime] :
    kernelWeight p (2*m+1) ((p : ℝ)^r) ≤ (if r = 0 then 1 else 0) ∧
      (if r = 0 then 1 else 0) ≤ kernelWeight p (2*m) ((p : ℝ)^r) := by
  by_cases hr : r = 0
  · simp [hr, kernelWeight_one]
  · have hlo := unsigned_nonneg p (2*m+1) r (Nat.pos_of_ne_zero hr)
    have hhi := unsigned_nonneg p (2*m) r (Nat.pos_of_ne_zero hr)
    simpa [kernelWeight, hr, pow_succ, pow_mul] using And.intro hlo hhi

/-- The group of elements of ker(f) killed by p has order one precisely
when f is injective. Its order is always a power of p. -/
lemma kernel_torsion_rank {A G : Type*} [CommGroup A] [Group G] [Finite A]
    (p : ℕ) [Fact p.Prime] (hA : IsPGroup p A) (f : A →* G) :
    ∃ r : ℕ, Nat.card (powMonoidHom p : f.ker →* f.ker).ker = p^r ∧
      (r = 0 ↔ Function.Injective f) := by
  let K := (powMonoidHom p : f.ker →* f.ker).ker
  have hf := hA.to_subgroup f.ker
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hf.to_subgroup K)
  refine ⟨r, hr, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hK : Nat.card K = 1 := by simpa [h] using hr
    rcases hf.card_eq_or_dvd with hcard | hd
    · have : Subsingleton f.ker := (Nat.card_eq_one_iff_unique.mp hcard).1
      apply f.ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : f.ker) 1)
    · have hlo := prime_le_torsion_of_dvd p hd
      change p ≤ Nat.card K at hlo
      have hp := (Fact.out : p.Prime).one_lt
      omega
  · have hcard : Nat.card f.ker = 1 := by rw [f.ker_eq_bot h, Subgroup.card_bot]
    have hK := torsion_one_of_not_dvd p (A := f.ker) (by
      rw [hcard]
      exact (Fact.out : p.Prime).not_dvd_one)
    change Nat.card K = 1 at hK
    by_contra hn
    have hpow := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn
    omega

lemma kernelWeight_injective_bounds {A G : Type*} [CommGroup A] [Group G] [Finite A]
    (p m : ℕ) [Fact p.Prime] (hA : IsPGroup p A) (f : A →* G) :
    let t : ℝ := Nat.card (powMonoidHom p : f.ker →* f.ker).ker
    kernelWeight p (2*m+1) t ≤ (if Function.Injective f then 1 else 0) ∧
      (if Function.Injective f then 1 else 0) ≤ kernelWeight p (2*m) t := by
  obtain ⟨r, hr, hir⟩ := kernel_torsion_rank p hA f
  simpa only [hr, Nat.cast_pow, ← hir] using kernelWeight_bounds p m r

private noncomputable def bijectiveSurjections (A G : Type*) [Group A] [Group G] :
    {f : {f : A →* G // Function.Surjective f} // Function.Injective f.val} ≃ (A ≃* G) where
  toFun f := MulEquiv.ofBijective f.val.val ⟨f.property, f.val.property⟩
  invFun e := ⟨⟨e.toMonoidHom, e.surjective⟩, e.injective⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := MulEquiv.ext (fun _ => rfl)

local instance {A G : Type*} [Group A] [Group G] [Finite A] [Finite G] :
    Finite (A →* G) :=
  Finite.of_injective (fun f : A →* G => (f : A → G)) DFunLike.coe_injective

/-- The center is zero if the groups differ up to isomorphism. When they
are isomorphic, it is the number of automorphisms of the target. -/
lemma surjection_sieve {A G : Type*} [CommGroup A] [Group G] [Finite A] [Finite G]
    (p m : ℕ) [Fact p.Prime] (hA : IsPGroup p A) :
    letI := Fintype.ofFinite {f : A →* G // Function.Surjective f}
    let t (f : {f : A →* G // Function.Surjective f}) : ℝ :=
      Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker
    (∑ f, kernelWeight p (2*m+1) (t f)) ≤ (Nat.card (A ≃* G) : ℝ) ∧
      (Nat.card (A ≃* G) : ℝ) ≤ ∑ f, kernelWeight p (2*m) (t f) := by
  classical
  dsimp only
  let E := {f : A →* G // Function.Surjective f}
  let _ := Fintype.ofFinite E
  let indicator (f : E) : ℝ := if Function.Injective f.val then 1 else 0
  have hsum : ∑ f : E, indicator f = (Nat.card (A ≃* G) : ℝ) := by
    have hc := Nat.card_congr (bijectiveSurjections A G)
    rw [← hc, Nat.card_eq_fintype_card]
    simp [indicator, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext (fun x => by simp))
  rw [← hsum]
  exact ⟨Finset.sum_le_sum (fun f _ => (kernelWeight_injective_bounds p m hA f.val).1),
    Finset.sum_le_sum (fun f _ => (kernelWeight_injective_bounds p m hA f.val).2)⟩

end Syxtek.CohenLenstra
