import CohenLenstra.ArtinCorrelation
import CohenLenstra.MixedMomentCriterion

/-!
# The exact quadratic conjecture from prime-character evaluations

For each higher cyclic level, use only characters of prime order or the
trivial character. Their evaluations on lower torsion give the factors
in the mixed arithmetic averages needed for the original conjecture.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

local instance evaluationPrimeNeZero (p : ℕ) [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] rootCharacterFintype

noncomputable def primeEvaluationFactor (p : ℕ) [Fact p.Prime]
    (A : Type) [CommGroup A] [Finite A] : ℕ → ℝ
  | 0 => 1
  | j+1 =>
    let H := (powMonoidHom (p^j) : A →* A).ker
    (∑ χ : A →* rootsOfUnity p ℂ, ((p : ℝ) * Nat.card (χ.comp H.subtype).ker - Nat.card H)) /
      ((p : ℝ)-1)

theorem prime_evaluation_factor_eq (p : ℕ) [Fact p.Prime] (A : Type) [CommGroup A] [Finite A]
    (j : ℕ) : primeEvaluationFactor p A j = Nat.card (powMonoidHom (p^j) : A →* A).ker := by
  cases j with
  | zero =>
    have h : (powMonoidHom 1 : A →* A).ker = ⊥ := by
      ext a
      simp [MonoidHom.mem_ker,powMonoidHom]
    simp [primeEvaluationFactor,h]
  | succ j =>
    let H := (powMonoidHom (p^j) : A →* A).ker
    have h : ((p : ℝ)-1) * Nat.card (powMonoidHom ((p^j)*p) : A →* A).ker =
        ∑ χ : A →* rootsOfUnity p ℂ, ((p : ℝ)* Nat.card (χ.comp H.subtype).ker - Nat.card H) := by
      exact_mod_cast torsion_from_character_evaluations A (p^j) p
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    change (∑ χ : A →* rootsOfUnity p ℂ,
      ((p : ℝ)* Nat.card (χ.comp H.subtype).ker - Nat.card H)) / ((p : ℝ)-1) = _
    rw [← h, pow_succ, mul_comm ((p : ℝ)-1), mul_div_cancel_right₀ _ (by linarith)]

private abbrev Fields (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance evaluationSquarefree {X : ℕ} (d : Fields X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance evaluationNeOne {X : ℕ} (d : Fields X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev Cl {X : ℕ} (d : Fields X) := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

noncomputable def quadraticPrimeEvaluationMean (p : ℕ) [Fact p.Prime]
    {ι : Type} [Fintype ι] (j : ι → ℕ) (X : ℕ) : ℝ :=
  (∑ d : Fields X, ∏ i, primeEvaluationFactor p (Cl d) (j i)) / (imagQuadRadicandsUpTo X).card

theorem quadratic_prime_evaluation_mean_eq (p : ℕ) [Fact p.Prime]
    {ι : Type} [Fintype ι] (j : ι → ℕ) :
    quadraticPrimeEvaluationMean p j = quadraticMixedTorsionMean p j := by
  funext X
  simp only [quadraticPrimeEvaluationMean, quadraticMixedTorsionMean, prime_evaluation_factor_eq]

def QuadraticPrimeEvaluationLimits : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Type) [Fintype ι] (j : ι → ℕ),
    Tendsto (quadraticPrimeEvaluationMean p j) atTop (nhds (Nat.card (Subgroup (CyclicFactors p j)) : ℝ))

theorem quadratic_limit_from_prime_evaluations (h : QuadraticPrimeEvaluationLimits) :
    type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture := by
  apply quadratic_limit_from_mixed_torsion_moments
  intro p _ hp ι _ j
  rw [← quadratic_prime_evaluation_mean_eq]
  exact h p hp ι j

end Syxtek.CohenLenstra
