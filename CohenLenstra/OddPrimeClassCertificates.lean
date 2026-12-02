import CohenLenstra.PrimitiveIdealClassCertificates
import CohenLenstra.SmallPrimeSubgroups

/-! A class-number upper bound can certify the exact Sylow type in the site's ordering. -/

namespace Syxtek.CohenLenstra.OddPrimeClassCertificates

open CohenLenstraHeuristics
open scoped Classical NumberField

def ClassNumberBound (upper : ℤ → ℕ) (d : ℤ) : Prop :=
  ∀ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) ≤ upper d

def LargeBound (p : ℕ) (upper : ℤ → ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    p * Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) ≤ upper d

def HasWitness (p : ℕ) (G : Type*) [CommGroup G] (upper : ℤ → ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    ∃ J : Subgroup (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))),
      upper d < p * Nat.card J ∧ ∃ Q : Sylow p J, Nonempty (Q ≃* G)

theorem witness_implies_registered_type (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    (upper : ℤ → ℕ) (d : ℤ) (major : ClassNumberBound upper d) :
    HasWitness p G upper d → HasQuadPSylowIso p G d := by
  rintro ⟨hs, hn, J, tight, e⟩
  let : Fact (Squarefree d) := ⟨hs⟩
  let : Fact (d ≠ 1) := ⟨hn⟩
  have primeTo := PrimitiveIdealClassCertificates.excludes_index_divisor J le_rfl (major hs hn) tight
  exact ⟨hs, hn, (recovered_sylow_type p J primeTo G).mp e⟩

theorem registered_type_has_witness (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    (upper : ℤ → ℕ) (d : ℤ) (good : ¬ LargeBound p upper d) :
    HasQuadPSylowIso p G d → HasWitness p G upper d := by
  rintro ⟨hs, hn, e⟩
  let : Fact (Squarefree d) := ⟨hs⟩
  let : Fact (d ≠ 1) := ⟨hn⟩
  let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
  have tight : upper d < p * Nat.card A := lt_of_not_ge (fun h => good ⟨hs, hn, h⟩)
  have primeTo : ¬ p ∣ (⊤ : Subgroup A).index := by
    simpa using (Fact.out : p.Prime).not_dvd_one
  exact ⟨hs, hn, ⊤, by simpa only [Subgroup.card_top] using tight,
    (recovered_sylow_type p (⊤ : Subgroup A) primeTo G).mpr e⟩

theorem registered_count_error (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    (X : ℕ) (upper : ℤ → ℕ) (major : ∀ d ∈ imagQuadRadicandsUpTo X, ClassNumberBound upper d) :
    |(((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) -
       ((imagQuadRadicandsUpTo X).filter (HasWitness p G upper)).card| ≤
      ((imagQuadRadicandsUpTo X).filter (LargeBound p upper)).card := by
  exact card_filter_transfer _ _ _ _ fun d hd good =>
    ⟨registered_type_has_witness p G upper d good,
     witness_implies_registered_type p G upper d (major d hd)⟩

end Syxtek.CohenLenstra.OddPrimeClassCertificates
