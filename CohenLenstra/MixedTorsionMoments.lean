import CohenLenstra.HomFieldMoments
import CohenLenstra.CyclicQuotients
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The arithmetic hypothesis in terms of mixed torsion moments

For every finite list of prime powers, multiply the sizes of the
corresponding torsion groups for each quadratic field, and average.
The limits required by the ordinary surjection hypothesis are exactly
the numbers of subgroups in the corresponding products of cyclic groups.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

abbrev CyclicFactors (p : ℕ) {ι : Type} (j : ι → ℕ) :=
  (i : ι) → Multiplicative (ZMod (p ^ j i))

private theorem card_cyclic_factor (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card,ZMod.card]

private def homPiEquiv (A : Type*) [Group A] {ι : Type*} (C : ι → Type*) [∀ i, Group (C i)] :
    (A →* ((i : ι) → C i)) ≃ ((i : ι) → A →* C i) where
  toFun f i := (Pi.evalMonoidHom C i).comp f
  invFun f := MonoidHom.pi f
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := funext fun _ => MonoidHom.ext fun _ => rfl

theorem card_homs_cyclic_factors (p : ℕ) [NeZero p] {ι : Type} [Fintype ι] (j : ι → ℕ)
    (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* CyclicFactors p j) = ∏ i, Nat.card (powMonoidHom (p ^ j i) : A →* A).ker := by
  let C (i : ι) := Multiplicative (ZMod (p ^ j i))
  rw [Nat.card_congr (homPiEquiv A C),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let e : C i ≃* rootsOfUnity (p ^ j i) ℂ := mulEquivOfCyclicCardEq
    ((card_cyclic_factor _).trans (Complex.card_rootsOfUnity _).symm)
  rw [Nat.card_congr e.monoidHomCongrRightEquiv,card_characters_in_roots]

private abbrev Fields (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance {X : ℕ} (d : Fields X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance {X : ℕ} (d : Fields X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev Cl {X : ℕ} (d : Fields X) := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

noncomputable def quadraticMixedTorsionMean (p : ℕ) {ι : Type} [Fintype ι] (j : ι → ℕ) (X : ℕ) : ℝ :=
  (∑ d : Fields X, ∏ i, (Nat.card (powMonoidHom (p ^ j i) : Cl d →* Cl d).ker : ℝ)) /
    (imagQuadRadicandsUpTo X).card

theorem quadratic_hom_mean_cyclic_factors (p : ℕ) [NeZero p] {ι : Type} [Fintype ι] (j : ι → ℕ) :
    quadraticHomMean (CyclicFactors p j) = quadraticMixedTorsionMean p j := by
  funext X
  unfold quadraticHomMean quadraticMixedTorsionMean
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [card_homs_cyclic_factors,Nat.cast_prod]

private theorem hom_mean_congr {B C : Type} [CommGroup B] [CommGroup C] (e : B ≃* C) :
    quadraticHomMean B = quadraticHomMean C := by
  funext X
  unfold quadraticHomMean
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact_mod_cast Nat.card_congr (e.monoidHomCongrRightEquiv (M := Cl d))

def QuadraticMixedTorsionMoments : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ), Tendsto (quadraticMixedTorsionMean p j) atTop
    (nhds (Nat.card (Subgroup (CyclicFactors p j)) : ℝ))

theorem exists_equiv_cyclic_factors (p : ℕ) [Fact p.Prime] (B : Type*) [CommGroup B]
    [Finite B] (hg : IsPGroup p B) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → ℕ), Nonempty (B ≃* CyclicFactors p j) := by
  classical
  obtain ⟨ι,_,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
  have powers (i : ι) : ∃ k, n i = p ^ k := by
    let C (i : ι) := Multiplicative (ZMod (n i))
    let q := Pi.evalMonoidHom C i
    have hq : Function.Surjective q := fun a => ⟨Pi.mulSingle i a, Pi.mulSingle_eq_same i a⟩
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    obtain ⟨k,hk⟩ := (hg.of_surjective (q.comp e.toMonoidHom) (hq.comp e.surjective)).exists_card_eq
    exact ⟨k,(card_cyclic_factor (n i)).symm.trans hk⟩
  choose j hj using powers
  let ef (i : ι) : Multiplicative (ZMod (n i)) ≃* Multiplicative (ZMod (p ^ j i)) := by
    rw [← hj i]
  exact ⟨ι,inferInstance,j,⟨e.trans (MulEquiv.piCongrRight ef)⟩⟩

theorem arithmetic_H1_iff_mixed_torsion_moments :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 ↔
      QuadraticMixedTorsionMoments := by
  rw [arithmetic_H1_iff_hom_moments]
  constructor
  · intro h p _ hp ι _ j
    let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hg : IsPGroup p (CyclicFactors p j) := by
      refine IsPGroup.iff_card.mpr ⟨∑ i, j i,?_⟩
      change Nat.card ((i : ι) → Multiplicative (ZMod (p ^ j i))) = _
      rw [Nat.card_pi]
      simp only [card_cyclic_factor,Finset.prod_pow_eq_pow_sum]
    rw [← quadratic_hom_mean_cyclic_factors]
    exact h p hp (CommGrpCat.of (CyclicFactors p j)) inferInstance hg
  · intro h p _ hp B hB hg
    classical
    let : Finite B := hB
    let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨ι,_,j,⟨ea⟩⟩ := exists_equiv_cyclic_factors p B hg
    rw [hom_mean_congr ea,quadratic_hom_mean_cyclic_factors,Nat.card_congr ea.mapSubgroup.toEquiv]
    exact h p hp ι j

end Syxtek.CohenLenstra
