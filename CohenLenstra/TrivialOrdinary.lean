import CohenLenstra.ElementaryQuotients
import CohenLenstra.MomentCriterion
import CohenLenstra.OrdinaryMoments

/-!
# Elementary quotient moments suffice for the trivial Sylow subgroup

For the trivial target, there is one marked map per field. Maps onto the
elementary abelian groups give exactly its kernel polynomials. Thus the
ordinary arithmetic moments imply this part of the original conjecture
without the general finite-group approximation hypothesis.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

private abbrev FieldSample (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance trivialOrdinarySquarefree {X : ℕ} (d : FieldSample X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance trivialOrdinaryNeOne {X : ℕ} (d : FieldSample X) : Fact ((d : ℤ) ≠ 1) := by
  have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev Cl {X : ℕ} (d : FieldSample X) :=
  ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

private noncomputable abbrev P (p : ℕ) {X : ℕ} (d : FieldSample X) : Sylow p (Cl d) := default

local instance trivialOrdinaryFiniteHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private noncomputable abbrev trivialOrdinaryEpiFintype {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] : Fintype {f : A →* B // Function.Surjective f} := Fintype.ofFinite _

attribute [local instance] trivialOrdinaryEpiFintype

private lemma unit_kernel_torsion {A : Type*} [CommGroup A] (f : A →* Unit) (p : ℕ) :
    Nat.card (powMonoidHom p : f.ker →* f.ker).ker = Nat.card (powMonoidHom p : A →* A).ker := by
  let e := MulEquiv.ofBijective f.ker.subtype ⟨Subtype.val_injective,
    fun a => ⟨⟨a, Subsingleton.elim (f a) 1⟩, rfl⟩⟩
  apply Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun x => ?_))
  change x^p=1 ↔ (e x)^p=1
  rw [← map_pow, e.map_eq_one_iff]

/-- Finite upper and lower bounds for the trivial Sylow event, expressed
solely through ordinary quotient counts of the original source group. -/
theorem trivial_bounds_from_elementary_quotients (p : ℕ) [Fact p.Prime] (A C : Type*)
    [CommGroup A] [Finite A] [CommGroup C] [Finite C] (hC : Nat.card C = p) (m : ℕ) :
    let cut (n : ℕ) := ∑ k ∈ Finset.range (n+1), ((-1 : ℝ)^k / momentDenominator p k) *
      (Nat.card {f : A →* (Fin k → C) // Function.Surjective f} : ℝ)
    cut (2*m+1) ≤ (if ¬ p ∣ Nat.card A then 1 else 0) ∧
      (if ¬ p ∣ Nat.card A then 1 else 0) ≤ cut (2*m) := by
  let K := (powMonoidHom p : A →* A).ker
  have hk : IsPGroup p K := by
    intro x
    refine ⟨1, Subtype.ext ?_⟩
    simpa only [pow_one, Subgroup.coe_pow, Subgroup.coe_one] using
      show (x : A)^p = 1 from x.property
  obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp hk
  have hzero : r=0 ↔ ¬ p ∣ Nat.card A := by
    constructor
    · rintro rfl h
      have hlo := prime_le_torsion_of_dvd p h
      change p ≤ Nat.card K at hlo
      rw [hr, pow_zero] at hlo
      exact (Fact.out : p.Prime).one_lt.not_ge hlo
    · intro h
      have hone := torsion_one_of_not_dvd p h
      change Nat.card K = 1 at hone
      by_contra hn
      exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn).ne' (hr.symm.trans hone)
  have hreal : (Nat.card K : ℝ) = (p : ℝ)^r := by exact_mod_cast hr
  have bound := kernelWeight_bounds p m r
  simp only [← hreal, hzero, kernelWeight_expansion] at bound
  simpa only [card_surjections_elementary p A C hC, momentFactor, K] using bound

theorem trivial_marked_eq_elementary (p : ℕ) [Fact p.Prime] (C : Type*) [CommGroup C] [Finite C]
    (hC : Nat.card C = p) (k X : ℕ) :
    quadraticMarkedMoment p Unit k X =
      (∑ d : FieldSample X, (Nat.card {f : Cl d →* (Fin k → C) // Function.Surjective f} : ℝ)) /
      (imagQuadRadicandsUpTo X).card := by
  classical
  unfold quadraticMarkedMoment
  rw [Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  let E := {f : P p d →* Unit // Function.Surjective f}
  let : Subsingleton E := ⟨fun f g => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
  let : Unique E := uniqueOfSubsingleton ⟨1, fun x => ⟨1, Subsingleton.elim _ _⟩⟩
  let : Fintype E := Fintype.ofFinite E
  change (∑ f : E, momentFactor p k (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker)) =
    (Nat.card {f : Cl d →* (Fin k → C) // Function.Surjective f} : ℝ)
  rw [Fintype.sum_unique, unit_kernel_torsion, ← torsion_card_sylow p (P p d),
    card_surjections_elementary p (Cl d) C hC]
  rfl

/-- For each odd prime, only ordinary moments for elementary abelian targets
are used. The supplied family of class-field averages is the open input. -/
theorem trivial_limit_of_elementary_moments (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (C : Type*) [CommGroup C] [Finite C] (hC : Nat.card C = p)
    (moments : ∀ k : ℕ, Tendsto (fun X =>
      (∑ d : FieldSample X, (Nat.card {f : Cl d →* (Fin k → C) // Function.Surjective f} : ℝ)) /
        (imagQuadRadicandsUpTo X).card) atTop (nhds 1)) :
    Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p Unit)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 Unit)) := by
  apply quadratic_limit_of_marked_moments p hp Unit
  intro k
  exact (moments k).congr' (Eventually.of_forall (fun X =>
    (trivial_marked_eq_elementary p C hC k X).symm))

theorem trivial_case_of_arithmetic_H1
    (h1 : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p Unit)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 Unit)) := by
  let C := Multiplicative (ZMod p)
  have hc : Nat.card C = p := by simp [C, Nat.card_eq_fintype_card]
  apply trivial_limit_of_elementary_moments p hp C hc
  intro k
  have hg : IsPGroup p (Fin k → C) := IsPGroup.of_card (n := k) (by rw [Nat.card_fun, hc, Nat.card_fin])
  exact h1 p hp (CommGrpCat.of (Fin k → C)) inferInstance hg

end Syxtek.CohenLenstra
