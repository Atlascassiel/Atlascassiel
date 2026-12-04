import SmallIdealClassEquality
import CohenLenstra.TorsionProfiles

/-! Test the exact registered Sylow event using bounded integer norm equations. -/

namespace CohenLenstraWork.QuadraticPowerNormProfiles

open Filter CohenLenstraHeuristics SmallIdealClassEquality Syxtek.CohenLenstra
open scoped Classical NumberField Topology
universe u

def integerLayersMatch (p k : ℕ) (G : Type*) [CommGroup G] (d : ℤ) : Prop :=
  ∃ (hd : d < 0) (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    ∀ j ≤ k+1, arithmeticPowerCount hd (p^j) = torsionProfile p G j

theorem integer_layers_iff_sylow (p k : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G)
    (kill : ∀ x : G, x^(p^k) = 1) {d : ℤ} (hd : d < 0) :
    integerLayersMatch p k G d ↔ HasQuadPSylowIso p G d := by
  constructor
  · rintro ⟨_,hs,hn,test⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    let P : Sylow p A := default
    refine ⟨hs,hn,P,(p_group_iso_iff_bounded_profile p k P G P.isPGroup' hg kill).mpr ?_⟩
    intro j hj
    rw [← torsion_profile_sylow p A P j]
    exact (arithmetic_power_count_eq hd (p^j)).symm.trans (test j hj)
  · rintro ⟨hs,hn,P,⟨iso⟩⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    refine ⟨hd,hs,hn,fun j _ => ?_⟩
    exact (arithmetic_power_count_eq hd (p^j)).trans
      ((torsion_profile_sylow p _ P j).trans (torsion_profile_congr iso p j))

noncomputable def integerNormFrequency (p : ℕ) (G : Type*) [CommGroup G] (X : ℕ) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter (integerLayersMatch p ((Nat.card G).factorization p) G)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card

/-- The two field counts agree at every cutoff, before any limit is taken. -/
theorem integer_frequency_eq (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (X : ℕ) :
    integerNormFrequency p G X =
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        (imagQuadRadicandsUpTo X).card := by
  have kill (x : G) : x^(p^((Nat.card G).factorization p)) = 1 := by
    obtain ⟨k,hk⟩ := hg.exists_card_eq
    rw [hk,Nat.factorization_pow_self (Fact.out : p.Prime),← hk]
    exact pow_card_eq_one'
  have same : (imagQuadRadicandsUpTo X).filter (integerLayersMatch p ((Nat.card G).factorization p) G) =
      (imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G) := by
    apply Finset.filter_congr
    intro d h
    have le := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    exact integer_layers_iff_sylow p _ G hg kill (by omega)
  simp only [integerNormFrequency,same]

def IntegerNormLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G], IsPGroup p G →
    Tendsto (integerNormFrequency p G) atTop (𝓝 (cohenLenstraWeight p 0 G))

theorem exact_conjecture_iff_integer_norm_laws :
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.{u}) ↔
      IntegerNormLaws.{u} := by
  constructor <;> intro h p _ hp G _ _ hg
  · simpa only [funext (integer_frequency_eq p G hg)] using h p hp G hg
  · simpa only [funext (integer_frequency_eq p G hg)] using h p hp G hg

end CohenLenstraWork.QuadraticPowerNormProfiles
