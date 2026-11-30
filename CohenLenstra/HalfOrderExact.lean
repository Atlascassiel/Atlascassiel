import CohenLenstra.HalfOrderProfile
import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! # The exact conjecture using the class number and half the order exponent -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped Classical NumberField

universe u

def HasQuadOrderReadings (p n : ℕ) (G : Type*) [CommGroup G] (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    (Nat.card A).factorization p = n ∧
      ∀ j ≤ n/2, torsionProfile p A j = torsionProfile p G j

theorem order_readings_iff_quad_sylow (p n : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G) (size : Nat.card G = p^n) (d : ℤ) :
    HasQuadOrderReadings p n G d ↔ HasQuadPSylowIso p G d := by
  constructor
  · rintro ⟨hs,hn,ord,reads⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    let P : Sylow p A := default
    have cardP : Nat.card P = p^n := by rw [P.card_eq_multiplicity,ord]
    refine ⟨hs,hn,P,(p_group_iso_iff_half_order_profile p n P G P.isPGroup' hg cardP size).mpr ?_⟩
    intro j hj
    exact (torsion_profile_sylow p A P j).symm.trans (reads j hj)
  · rintro ⟨hs,hn,P,⟨e⟩⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    have sizeP := (Nat.card_congr e.toEquiv).trans size
    rw [P.card_eq_multiplicity] at sizeP
    refine ⟨hs,hn,pow_right_injective₀ (Fact.out : p.Prime).pos (Fact.out : p.Prime).ne_one sizeP,?_⟩
    intro j _
    exact (torsion_profile_sylow p _ P j).trans (torsion_profile_congr e p j)

noncomputable def orderReadingFrequency (p : ℕ) (G : Type*) [CommGroup G] (X : ℕ) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter (HasQuadOrderReadings p ((Nat.card G).factorization p) G)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card

theorem order_reading_frequency_eq (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (X : ℕ) :
    orderReadingFrequency p G X = (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card := by
  obtain ⟨n,size⟩ := hg.exists_card_eq
  have pred : HasQuadOrderReadings p n G = HasQuadPSylowIso p G :=
    funext fun d => propext (order_readings_iff_quad_sylow p n G hg size d)
  simp only [orderReadingFrequency,size,Nat.factorization_pow_self (Fact.out : p.Prime),pred]

def QuadraticOrderReadingLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G], IsPGroup p G →
    Tendsto (orderReadingFrequency p G) atTop (nhds (cohenLenstraWeight p 0 G))

theorem exact_quadratic_iff_order_readings :
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.{u}) ↔
      QuadraticOrderReadingLaws.{u} := by
  constructor <;> intro h p _ hp G _ _ hg
  · simpa only [funext (order_reading_frequency_eq p G hg)] using h p hp G hg
  · simpa only [funext (order_reading_frequency_eq p G hg)] using h p hp G hg

end Syxtek.CohenLenstra
