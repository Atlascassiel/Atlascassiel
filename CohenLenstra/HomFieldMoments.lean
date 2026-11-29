import CohenLenstra.HomImageCounts
import CohenLenstra.OrdinaryMoments

/-!
# Ordinary surjections and all homomorphisms on the quadratic sample

Counting every homomorphism once by its image yields a finite triangular
system on the subgroup lattice. Induction on the target order recovers
all surjection means from the means for all homomorphisms.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

attribute [local instance] finiteSubgroups

private abbrev Fields (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance {X : ℕ} (d : Fields X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance {X : ℕ} (d : Fields X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev Cl {X : ℕ} (d : Fields X) := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

noncomputable def quadraticHomMean (B : Type) [CommGroup B] (X : ℕ) : ℝ :=
  (∑ d : Fields X, (Nat.card (Cl d →* B) : ℝ)) / (imagQuadRadicandsUpTo X).card

noncomputable def quadraticOntoMean (B : Type) [CommGroup B] (X : ℕ) : ℝ :=
  (∑ d : Fields X, (Nat.card {f : Cl d →* B // Function.Surjective f} : ℝ)) /
    (imagQuadRadicandsUpTo X).card

theorem quadratic_hom_mean_eq (B : Type) [CommGroup B] [Finite B] (X : ℕ) :
    quadraticHomMean B X = ∑ S : Subgroup B, quadraticOntoMean S X := by
  unfold quadraticHomMean quadraticOntoMean
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [card_homs_by_image (Cl d) B,Nat.cast_sum,Finset.sum_div]

private theorem onto_mean_congr {B C : Type} [CommGroup B] [CommGroup C] (e : B ≃* C) :
    quadraticOntoMean B = quadraticOntoMean C := by
  funext X
  unfold quadraticOntoMean
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquiv e.monoidHomCongrRightEquiv fun f => by
    change Function.Surjective f ↔ Function.Surjective (fun a => e (f a))
    exact ⟨fun h => e.surjective.comp h, fun h y => by
      obtain ⟨a,ha⟩ := h (e y)
      exact ⟨a,e.injective ha⟩⟩

/-- The proposed mean of all homomorphisms is the number of subgroups of the target. -/
def QuadraticHomMoments : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (B : CommGrpCat.{0}), Finite B → IsPGroup p B →
    Tendsto (quadraticHomMean B) atTop (nhds (Nat.card (Subgroup B) : ℝ))

theorem arithmetic_H1_iff_hom_moments :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 ↔
      QuadraticHomMoments := by
  classical
  constructor
  · intro h p _ hp B hB hg
    let : Finite B := hB
    have hs (S : Subgroup B) : Tendsto (quadraticOntoMean S) atTop (nhds 1) :=
      h p hp (CommGrpCat.of S) inferInstance (hg.to_subgroup S)
    have hsum := tendsto_finsetSum Finset.univ (fun S _ => hs S)
    simpa [← quadratic_hom_mean_eq,Nat.card_eq_fintype_card] using hsum
  · intro h p _ hp B hB hg
    change Tendsto (quadraticOntoMean B) atTop (nhds 1)
    suffices allOrders : ∀ n (C : CommGrpCat.{0}) [Finite C], Nat.card C = n → IsPGroup p C →
        Tendsto (quadraticOntoMean C) atTop (nhds 1) by
      let : Finite B := hB
      exact allOrders _ B rfl hg
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C _ hn hc
      let proper := (Finset.univ : Finset (Subgroup C)).erase ⊤
      have lower (S : Subgroup C) (hs : S ∈ proper) :
          Tendsto (quadraticOntoMean S) atTop (nhds 1) := by
        have hne := (Finset.mem_erase.mp hs).1
        have hlt : Nat.card S < Nat.card C :=
          lt_of_le_of_ne S.card_le_card_group (fun he => hne (S.eq_top_of_card_eq he))
        exact ih _ (hn ▸ hlt) (CommGrpCat.of S) rfl (hc.to_subgroup S)
      have hsub := (h p hp C inferInstance hc).sub (tendsto_finsetSum proper lower)
      have hcard : proper.card + 1 = Nat.card (Subgroup C) := by
        rw [Nat.card_eq_fintype_card]
        exact Finset.card_erase_add_one (Finset.mem_univ (⊤ : Subgroup C))
      have hvalue : (Nat.card (Subgroup C) : ℝ) - (∑ _S ∈ proper, (1 : ℝ)) = 1 := by
        have hcast : (proper.card : ℝ) + 1 = (Nat.card (Subgroup C) : ℝ) := by exact_mod_cast hcard
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      rw [hvalue] at hsub
      apply hsub.congr
      intro X
      rw [quadratic_hom_mean_eq]
      have hs := Finset.sum_erase_add (Finset.univ : Finset (Subgroup C))
        (fun S : Subgroup C => quadraticOntoMean S X) (Finset.mem_univ ⊤)
      have htop := congrFun (onto_mean_congr (Subgroup.topEquiv : (⊤ : Subgroup C) ≃* C)) X
      change (∑ S : Subgroup C, quadraticOntoMean S X) -
        (∑ S ∈ (Finset.univ : Finset (Subgroup C)).erase ⊤, quadraticOntoMean S X) = quadraticOntoMean C X
      linarith

end Syxtek.CohenLenstra
