import CohenLenstra.CyclicPowers
import CohenLenstra.OrdinaryMoments

/-!
# Arithmetic means for cyclic prime-power quotients

On the discriminant sample in the conjecture, mean one for all cyclic
prime-power quotient counts is equivalent to mean j+1 for the sizes of
the p^j-torsion subgroups.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

private abbrev Fields (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance {X : ℕ} (d : Fields X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance {X : ℕ} (d : Fields X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev Cl {X : ℕ} (d : Fields X) := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

noncomputable def quadraticTorsionMean (p j X : ℕ) : ℝ :=
  (∑ d : Fields X, (Nat.card (powMonoidHom (p^j) : Cl d →* Cl d).ker : ℝ)) /
    (imagQuadRadicandsUpTo X).card

noncomputable def cyclicQuotientMean (p j X : ℕ) : ℝ :=
  (∑ d : Fields X, (Nat.card {f : Cl d →* rootsOfUnity (p^(j+1)) ℂ //
    Function.Surjective f} : ℝ)) / (imagQuadRadicandsUpTo X).card

theorem cyclic_quotient_mean_eq (p j X : ℕ) [Fact p.Prime] :
    cyclicQuotientMean p j X = quadraticTorsionMean p (j+1) X - quadraticTorsionMean p j X := by
  let term (A : Type) [CommGroup A] (k : ℕ) := (powMonoidHom (p^k) : A →* A).ker
  have leT (A : Type) [CommGroup A] : term A j ≤ term A (j+1) := by
    intro a ha
    change a^(p^(j+1)) = 1
    rw [pow_succ, pow_mul, show a^(p^j) = 1 from ha, one_pow]
  unfold cyclicQuotientMean quadraticTorsionMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [card_surjections_cyclic_prime_power, Nat.cast_sub (Subgroup.card_le_of_le (leT (Cl d)))]

private theorem quadratic_torsion_zero_limit (p : ℕ) :
    Tendsto (quadraticTorsionMean p 0) atTop (nhds 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with X hx
  have hmem : (-1 : ℤ) ∈ imagQuadRadicandsUpTo X := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,by simp,?_⟩
    have hu : (NumberField.quadFundDisc (-1)).natAbs = 4 := by decide
    simpa only [hu] using hx
  have hn : ((imagQuadRadicandsUpTo X).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_,hmem⟩).ne'
  have hker (d : Fields X) : (powMonoidHom 1 : Cl d →* Cl d).ker = ⊥ := by
    ext a
    simp [MonoidHom.mem_ker, powMonoidHom]
  simp [quadraticTorsionMean, hker, hn, Fields]

theorem cyclic_moments_iff_torsion_means (p : ℕ) [Fact p.Prime] :
    (∀ j, Tendsto (cyclicQuotientMean p j) atTop (nhds 1)) ↔
    (∀ j, Tendsto (quadraticTorsionMean p j) atTop (nhds ((j : ℝ)+1))) := by
  constructor
  · intro h j
    induction j with
    | zero => simpa using quadratic_torsion_zero_limit p
    | succ j ih =>
      have hsum := (h j).add ih
      have he : 1 + ((j : ℝ)+1) = ((j+1 : ℕ) : ℝ)+1 := by push_cast; ring
      rw [he] at hsum
      exact hsum.congr (fun X => by simp [cyclic_quotient_mean_eq])
  · intro h j
    have hsub := (h (j+1)).sub (h j)
    have he : (((j+1 : ℕ) : ℝ)+1) - ((j : ℝ)+1) = 1 := by push_cast; ring
    rw [he] at hsub
    exact hsub.congr (fun X => (cyclic_quotient_mean_eq p j X).symm)

theorem torsion_means_of_arithmetic_H1
    (h1 : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (j : ℕ) :
    Tendsto (quadraticTorsionMean p j) atTop (nhds ((j : ℝ)+1)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply (cyclic_moments_iff_torsion_means p).mp _ j
  intro k
  have hg : IsPGroup p (rootsOfUnity (p^(k+1)) ℂ) :=
    IsPGroup.iff_card.mpr ⟨k+1, Complex.card_rootsOfUnity _⟩
  exact h1 p hp (CommGrpCat.of (rootsOfUnity (p^(k+1)) ℂ)) inferInstance hg

end Syxtek.CohenLenstra
