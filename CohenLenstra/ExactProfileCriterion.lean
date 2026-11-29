import CohenLenstra.TorsionProfiles
import CohenLenstra.PrimeEvaluationCriterion

/-!
# Exact frequencies from bounded tests on prime characters

For a target of order p^n, use the joint evaluation sizes through level
n + 1. Every field contributes either zero or one. These frequencies
are identical to the original frequencies at each cutoff.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped Classical NumberField

universe u

def HasQuadEvaluationProfile (p : ℕ) [Fact p.Prime] (k : ℕ) (G : Type*) [CommGroup G] (d : ℤ) : Prop :=
  ∃ (hsf : Squarefree d) (hne : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hsf⟩
    letI : Fact (d ≠ 1) := ⟨hne⟩
    ∀ j ≤ k+1, primeEvaluationFactor p (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) j =
      (torsionProfile p G j : ℝ)

theorem bounded_evaluations_iff_quad_iso (p k : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G) (kill : ∀ x : G, x^(p^k) = 1) (d : ℤ) :
    HasQuadEvaluationProfile p k G d ↔ HasQuadPSylowIso p G d := by
  constructor
  · rintro ⟨hs,hn,h⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    let P : Sylow p A := default
    refine ⟨hs,hn,P,(p_group_iso_iff_bounded_profile p k P G P.isPGroup' hg kill).mpr ?_⟩
    intro j hj
    rw [← torsion_profile_sylow p A P j]
    have hh := h j hj
    rw [prime_evaluation_factor_eq] at hh
    exact_mod_cast hh
  · rintro ⟨hs,hn,P,⟨e⟩⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    refine ⟨hs,hn,?_⟩
    intro j _
    rw [prime_evaluation_factor_eq]
    exact_mod_cast (torsion_profile_sylow p _ P j).trans (torsion_profile_congr e p j)

noncomputable def quadraticBoundedProfileFrequency (p : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] (X : ℕ) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter (HasQuadEvaluationProfile p ((Nat.card G).factorization p) G)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card

theorem quadratic_bounded_profile_frequency_eq (p : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G) (X : ℕ) :
    quadraticBoundedProfileFrequency p G X =
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) / (imagQuadRadicandsUpTo X).card := by
  have kill (x : G) : x^(p^((Nat.card G).factorization p)) = 1 := by
    obtain ⟨k,hk⟩ := hg.exists_card_eq
    rw [hk,Nat.factorization_pow_self (Fact.out : p.Prime),← hk]
    exact pow_card_eq_one'
  have e : HasQuadEvaluationProfile p ((Nat.card G).factorization p) G = HasQuadPSylowIso p G :=
    funext fun d => propext (bounded_evaluations_iff_quad_iso p _ G hg kill d)
  simp only [quadraticBoundedProfileFrequency,e]

def QuadraticBoundedEvaluationLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G], IsPGroup p G →
    Tendsto (quadraticBoundedProfileFrequency p G) atTop (nhds (cohenLenstraWeight p 0 G))

theorem exact_quadratic_iff_bounded_evaluations :
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.{u}) ↔
      QuadraticBoundedEvaluationLaws.{u} := by
  constructor <;> intro h p _ hp G _ _ hg
  · simpa only [funext (quadratic_bounded_profile_frequency_eq p G hg)] using h p hp G hg
  · simpa only [funext (quadratic_bounded_profile_frequency_eq p G hg)] using h p hp G hg

end Syxtek.CohenLenstra
