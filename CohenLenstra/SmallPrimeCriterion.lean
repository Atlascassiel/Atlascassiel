import CohenLenstra.SmallPrimeSubgroups

/-! # The exact quadratic-field frequencies from small prime ideal classes

At each cutoff a single exceptional set bounds the error for every target.
If its density tends to zero, either frequency law implies the other.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped Classical NumberField

universe u

def HasSmallPrimeSylow (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    (bound : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    ∃ Q : Sylow p (smallPrimeClasses (QuadraticAlgebra ℚ d 0) bound), Nonempty (Q ≃* G)

def MissesPrimeSylow (p bound : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    p ∣ (smallPrimeClasses (QuadraticAlgebra ℚ d 0) bound).index

private theorem agree_away_from_bad (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    (bound : ℕ) (d : ℤ) (good : ¬ MissesPrimeSylow p bound d) :
    HasQuadPSylowIso p G d ↔ HasSmallPrimeSylow p G bound d := by
  constructor
  · rintro ⟨hs,hn,e⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    exact ⟨hs,hn,(small_prime_class_group_iff p (QuadraticAlgebra ℚ d 0) bound
      (fun hd => good ⟨hs,hn,hd⟩) G).mpr e⟩
  · rintro ⟨hs,hn,e⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    exact ⟨hs,hn,(small_prime_class_group_iff p (QuadraticAlgebra ℚ d 0) bound
      (fun hd => good ⟨hs,hn,hd⟩) G).mp e⟩

noncomputable def quadraticFieldShare (X : ℕ) (test : ℤ → Prop) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter test).card : ℝ) / (imagQuadRadicandsUpTo X).card

theorem small_prime_frequency_error (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    (X bound : ℕ) :
    |quadraticFieldShare X (HasQuadPSylowIso p G) -
      quadraticFieldShare X (HasSmallPrimeSylow p G bound)| ≤
        quadraticFieldShare X (MissesPrimeSylow p bound) := by
  unfold quadraticFieldShare
  have dn : (0 : ℝ) ≤ (imagQuadRadicandsUpTo X).card := Nat.cast_nonneg _
  rw [← sub_div, abs_div, abs_of_nonneg dn]
  exact div_le_div_of_nonneg_right (card_filter_transfer _ _ _ _ fun d _ =>
    agree_away_from_bad p G bound d) (Nat.cast_nonneg _)

def SmallPrimeFrequencyLaws (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G], IsPGroup p G →
    Tendsto (fun X => quadraticFieldShare X (HasSmallPrimeSylow p G (bound p X)))
      atTop (nhds (cohenLenstraWeight p 0 G))

theorem exact_quadratic_iff_small_prime_laws (bound : ℕ → ℕ → ℕ)
    (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Tendsto (fun X => quadraticFieldShare X (MissesPrimeSylow p (bound p X))) atTop (nhds 0)) :
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.{u}) ↔
      SmallPrimeFrequencyLaws.{u} bound := by
  have diff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (G : Type u) [CommGroup G] :
      Tendsto (fun X => quadraticFieldShare X (HasQuadPSylowIso p G) -
        quadraticFieldShare X (HasSmallPrimeSylow p G (bound p X))) atTop (nhds 0) := by
    have h := density p hp
    have neg : Tendsto (fun X => -quadraticFieldShare X (MissesPrimeSylow p (bound p X)))
        atTop (nhds 0) := by simpa only [neg_zero] using h.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le neg h
      (fun X => (abs_le.mp (small_prime_frequency_error p G X _)).1)
      (fun X => (abs_le.mp (small_prime_frequency_error p G X _)).2)
  constructor <;> intro h p _ hp G _ _ hG
  · have full : Tendsto (fun X => quadraticFieldShare X (HasQuadPSylowIso p G)) atTop
        (nhds (cohenLenstraWeight p 0 G)) := h p hp G hG
    simpa only [sub_zero, sub_sub_cancel] using full.sub (diff p hp G)
  · have small := h p hp G hG
    have full := (diff p hp G).add small
    simpa only [zero_add, sub_add_cancel, quadraticFieldShare] using full

end Syxtek.CohenLenstra
