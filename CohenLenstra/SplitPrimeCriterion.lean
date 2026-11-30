import CohenLenstra.PrimePowerReadings
import CohenLenstra.SmallPrimeCriterion

/-! # Exact frequency laws from the power classes of small split primes -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped Classical NumberField

universe u

def HasSplitPrimeReadings (p k : ℕ) (G : Type*) [CommGroup G] (Y : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    ∀ j ≤ k+1,
      |splitPowerReading (QuadraticAlgebra ℚ d 0) Y (p^j) - (torsionProfile p G j : ℝ)⁻¹| <
        reciprocalMargin (torsionProfile p G j)

def InaccurateSplitPrimeReadings (p k : ℕ) (G : Type*) [CommGroup G] (Y : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let K := QuadraticAlgebra ℚ d 0
    ∃ j ≤ k+1, reciprocalMargin (torsionProfile p G j) ≤
      |splitPowerReading K Y (p^j) - (torsionProfile p (ClassGroup (𝓞 K)) j : ℝ)⁻¹|

private theorem classify_from_readings (p k : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    [Finite G] (hG : IsPGroup p G) (kill : ∀ x : G, x^(p^k) = 1) (Y : ℕ) (d : ℤ)
    (good : ¬ InaccurateSplitPrimeReadings p k G Y d) :
    HasSplitPrimeReadings p k G Y d ↔ HasQuadPSylowIso p G d := by
  have fieldIff (hs : Squarefree d) (hn : d ≠ 1) :=
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    readings_recognize_sylow p k G hG kill (QuadraticAlgebra ℚ d 0) Y
      (fun j hj => lt_of_not_ge fun wrong => good ⟨hs,hn,j,hj,wrong⟩)
  constructor
  · rintro ⟨hs,hn,v⟩
    exact ⟨hs,hn,(fieldIff hs hn).mp v⟩
  · rintro ⟨hs,hn,v⟩
    exact ⟨hs,hn,(fieldIff hs hn).mpr v⟩

theorem split_reading_frequency_error (p k : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    [Finite G] (hG : IsPGroup p G) (kill : ∀ x : G, x^(p^k) = 1) (X Y : ℕ) :
    |quadraticFieldShare X (HasSplitPrimeReadings p k G Y) -
      quadraticFieldShare X (HasQuadPSylowIso p G)| ≤
        quadraticFieldShare X (InaccurateSplitPrimeReadings p k G Y) := by
  unfold quadraticFieldShare
  have dn : (0 : ℝ) ≤ (imagQuadRadicandsUpTo X).card := Nat.cast_nonneg _
  rw [← sub_div,abs_div,abs_of_nonneg dn]
  exact div_le_div_of_nonneg_right (card_filter_transfer _ _ _ _ fun d _ =>
    classify_from_readings p k G hG kill Y d) dn

def QuadraticSplitReadingLaws (bound : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G], IsPGroup p G →
    ∀ k : ℕ, (∀ x : G, x^(p^k) = 1) →
    Tendsto (fun X => quadraticFieldShare X (HasSplitPrimeReadings p k G (bound p (k+1) X)))
      atTop (nhds (cohenLenstraWeight p 0 G))

theorem exact_quadratic_iff_split_prime_readings (bound : ℕ → ℕ → ℕ → ℕ)
    (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G],
      IsPGroup p G → ∀ k : ℕ, (∀ x : G, x^(p^k) = 1) →
      Tendsto (fun X => quadraticFieldShare X (InaccurateSplitPrimeReadings p k G (bound p (k+1) X)))
        atTop (nhds 0)) :
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.{u}) ↔
      QuadraticSplitReadingLaws.{u} bound := by
  have diff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (G : Type u) [CommGroup G] [Fintype G]
      (hG : IsPGroup p G) (k : ℕ) (kill : ∀ x : G, x^(p^k) = 1) :
      Tendsto (fun X => quadraticFieldShare X (HasSplitPrimeReadings p k G (bound p (k+1) X)) -
        quadraticFieldShare X (HasQuadPSylowIso p G)) atTop (nhds 0) := by
    have h := density p hp G hG k kill
    have neg : Tendsto (fun X => -quadraticFieldShare X (InaccurateSplitPrimeReadings p k G
        (bound p (k+1) X))) atTop (nhds 0) := by simpa only [neg_zero] using h.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le neg h
      (fun X => (abs_le.mp (split_reading_frequency_error p k G hG kill X _)).1)
      (fun X => (abs_le.mp (split_reading_frequency_error p k G hG kill X _)).2)
  constructor
  · intro h p _ hp G _ _ hG k kill
    have full : Tendsto (fun X => quadraticFieldShare X (HasQuadPSylowIso p G)) atTop
        (nhds (cohenLenstraWeight p 0 G)) := h p hp G hG
    simpa only [zero_add,sub_add_cancel] using (diff p hp G hG k kill).add full
  · intro h p _ hp G _ _ hG
    obtain ⟨k,hk⟩ := hG.exists_card_eq
    have kill (x : G) : x^(p^k) = 1 := by rw [← hk]; exact pow_card_eq_one'
    have readings := h p hp G hG k kill
    simpa only [sub_zero,sub_sub_cancel,quadraticFieldShare] using readings.sub (diff p hp G hG k kill)

end Syxtek.CohenLenstra
