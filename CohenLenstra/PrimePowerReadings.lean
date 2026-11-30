import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import CohenLenstra.TorsionProfiles

/-! # Recognizing a Sylow group from split-prime power tests

The measurement for a split rational prime asks whether an ideal above it
is an m-th power in the ideal class group. The theorem identifies the
target whenever the measured frequencies approximate reciprocal torsion.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics
open scoped Classical NumberField nonZeroDivisors

private def primeIdealsAbove (K : Type*) [Field K] [NumberField K]
    (q : ℕ) (I : (Ideal (𝓞 K))⁰) : Prop :=
  (I : Ideal (𝓞 K)).IsPrime ∧ (q : 𝓞 K) ∈ (I : Ideal (𝓞 K))

def hasTwoPrimesAbove (K : Type*) [Field K] [NumberField K] (q : ℕ) : Prop :=
  ∃ I J, primeIdealsAbove K q I ∧ primeIdealsAbove K q J ∧ I ≠ J

def hasPowerPrimeAbove (K : Type*) [Field K] [NumberField K] (q m : ℕ) : Prop :=
  ∃ I, primeIdealsAbove K q I ∧ ∃ a : ClassGroup (𝓞 K), a^m = ClassGroup.mk0 I

noncomputable def splitPowerReading (K : Type*) [Field K] [NumberField K] (Y m : ℕ) : ℝ :=
  let primes := (Finset.range (Y+1)).filter (fun q => q.Prime ∧ hasTwoPrimesAbove K q)
  ((primes.filter (fun q => hasPowerPrimeAbove K q m)).card : ℝ) / primes.card

noncomputable def reciprocalMargin (b : ℕ) : ℝ := ((b : ℝ)*((b : ℝ)+1))⁻¹ / 3

private theorem inv_gap_up {a b : ℕ} (ha : 0 < a) (ab : a < b) :
    ((a : ℝ)*((a : ℝ)+1))⁻¹ ≤ (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
  have h : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ab
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have mono : (b : ℝ)⁻¹ ≤ ((a : ℝ)+1)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (show (0 : ℝ) < a+1 by positivity) h
  calc
    _ = (a : ℝ)⁻¹ - ((a : ℝ)+1)⁻¹ := by field_simp; ring
    _ ≤ _ := sub_le_sub_left mono _

theorem reciprocal_nat_gap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    ((b : ℝ)*((b : ℝ)+1))⁻¹ ≤ |(a : ℝ)⁻¹ - (b : ℝ)⁻¹| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have ab : (a : ℝ) ≤ b := by exact_mod_cast h.le
    calc
      _ ≤ ((a : ℝ)*((a : ℝ)+1))⁻¹ := by
        apply inv_anti₀ (by positivity)
        gcongr
      _ ≤ _ := (inv_gap_up ha h).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (inv_gap_up hb h).trans (le_abs_self _)

theorem recognizes_reciprocal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (z : ℝ)
    (accurate : |z-(a : ℝ)⁻¹| < reciprocalMargin b) :
    |z-(b : ℝ)⁻¹| < reciprocalMargin b ↔ a = b := by
  refine ⟨fun close => ?_,fun eq => eq ▸ accurate⟩
  by_contra ne
  have gap := reciprocal_nat_gap ha hb ne
  have tri := abs_sub_le (a : ℝ)⁻¹ z (b : ℝ)⁻¹
  rw [abs_sub_comm (a : ℝ)⁻¹ z] at tri
  unfold reciprocalMargin at accurate close
  have pos : 0 < ((b : ℝ)*((b : ℝ)+1))⁻¹ := by positivity
  linarith

theorem readings_recognize_sylow (p k : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    [Finite G] (hG : IsPGroup p G) (kill : ∀ x : G, x^(p^k) = 1)
    (K : Type*) [Field K] [NumberField K] (Y : ℕ)
    (accuracy : ∀ j ≤ k+1,
      |splitPowerReading K Y (p^j) - (torsionProfile p (ClassGroup (𝓞 K)) j : ℝ)⁻¹| <
        reciprocalMargin (torsionProfile p G j)) :
    (∀ j ≤ k+1, |splitPowerReading K Y (p^j) - (torsionProfile p G j : ℝ)⁻¹| <
      reciprocalMargin (torsionProfile p G j)) ↔
        ∃ P : Sylow p (ClassGroup (𝓞 K)), Nonempty (P ≃* G) := by
  have localTest (j : ℕ) (hj : j ≤ k+1) :
      (|splitPowerReading K Y (p^j) - (torsionProfile p G j : ℝ)⁻¹| <
        reciprocalMargin (torsionProfile p G j)) ↔
        torsionProfile p (ClassGroup (𝓞 K)) j = torsionProfile p G j :=
    recognizes_reciprocal Nat.card_pos Nat.card_pos _ (accuracy j hj)
  constructor
  · intro h
    let P : Sylow p (ClassGroup (𝓞 K)) := default
    refine ⟨P,(p_group_iso_iff_bounded_profile p k P G P.isPGroup' hG kill).mpr ?_⟩
    intro j hj
    rw [← torsion_profile_sylow p _ P j]
    exact (localTest j hj).mp (h j hj)
  · rintro ⟨P,⟨e⟩⟩ j hj
    apply (localTest j hj).mpr
    exact (torsion_profile_sylow p _ P j).trans (torsion_profile_congr e p j)

end Syxtek.CohenLenstra
