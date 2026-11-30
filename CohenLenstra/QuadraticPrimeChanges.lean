import CohenLenstra.PrimeChangeMoments
import CohenLenstra.HomFieldMoments
import CohenLenstra.ExactOrdinaryCriterion

/-! # The exact quadratic conjecture from the mean changes of the quotient counts -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter Topology
open scoped BigOperators Classical NumberField

abbrev FinitePrimeTarget (p : ℕ) :=
  {B : CommGrpCat.{0} // Finite B ∧ IsPGroup p B}

noncomputable def nonidentityElements (B : Type) [CommGroup B] [Finite B] :
    Fin (Nat.card B - 1) ≃ {g : B // g ≠ 1} := by
  classical
  letI := Fintype.ofFinite B
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin,Fintype.card_subtype_compl]
  simp [Nat.card_eq_fintype_card]

noncomputable def quotientByMarkedElement {p : ℕ} (B : FinitePrimeTarget p)
    (i : Fin (Nat.card B.val - 1)) : FinitePrimeTarget p := by
  letI : Finite B.val := B.property.1
  let g := nonidentityElements B.val i
  let H := Subgroup.zpowers (g : B.val)
  exact ⟨CommGrpCat.of (B.val ⧸ H),inferInstance,B.property.2.to_quotient H⟩

private theorem marked_quotient_smaller {p : ℕ} (B : FinitePrimeTarget p)
    (i : Fin (Nat.card B.val - 1)) :
    Nat.card (quotientByMarkedElement B i).val < Nat.card B.val := by
  let : Finite B.val := B.property.1
  let g := nonidentityElements B.val i
  let H := Subgroup.zpowers (g : B.val)
  have nontrivial : H ≠ ⊥ := fun h => g.property (Subgroup.zpowers_eq_bot.mp h)
  have hh : 1 < Nat.card H := by
    have h₀ : 0 < Nat.card H := Nat.card_pos
    have h₁ : Nat.card H ≠ 1 := fun h => nontrivial (Subgroup.card_eq_one.mp h)
    omega
  change Nat.card (B.val ⧸ H) < Nat.card B.val
  rw [← H.index_eq_card,← H.index_mul_card]
  simpa using Nat.mul_lt_mul_of_pos_left hh (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)

/-- The conditional prime average computed by the one-row, one-column identity.
The zero marked element contributes the original target itself. -/
noncomputable def changedQuadraticOntoMean {p : ℕ} (B : FinitePrimeTarget p) (X : ℕ) : ℝ :=
  (quadraticOntoMean B.val X +
    ∑ i, quadraticOntoMean (quotientByMarkedElement B i).val X) / (Nat.card B.val : ℝ)

def QuadraticPrimeChangeBalance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ B : FinitePrimeTarget p,
    Tendsto (fun X => changedQuadraticOntoMean B X - quadraticOntoMean B.val X) atTop (𝓝 0)

private theorem one_target_mean (B : CommGrpCat.{0}) [Finite B] (h : Nat.card B = 1) :
    Tendsto (quadraticOntoMean B) atTop (𝓝 1) := by
  let : Subsingleton B := (Nat.card_eq_one_iff_unique.mp h).1
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 4] with X hX
  have positive : 0 < (imagQuadRadicandsUpTo X).card := by
    apply Finset.card_pos.mpr
    refine ⟨-1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,?_,?_⟩⟩
    · simp
    · have disc : (NumberField.quadFundDisc (-1)).natAbs = 4 := by decide
      simpa only [disc] using hX
  have count (A : Type) [CommGroup A] :
      Nat.card {f : A →* B // Function.Surjective f} = 1 := by
    let : Subsingleton {f : A →* B // Function.Surjective f} :=
      ⟨fun f g => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
    exact Nat.card_of_subsingleton ⟨1,fun b => ⟨1,Subsingleton.elim _ b⟩⟩
  unfold quadraticOntoMean
  simp [count,(show ((imagQuadRadicandsUpTo X).card : ℝ) ≠ 0 by exact_mod_cast positive.ne')]

theorem ordinary_moments_iff_prime_change :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 ↔
      QuadraticPrimeChangeBalance := by
  constructor
  · intro moments p _ hp B
    have stable (C : FinitePrimeTarget p) : Tendsto (quadraticOntoMean C.val) atTop (𝓝 1) :=
      moments p hp C.val C.property.1 C.property.2
    let : Finite B.val := B.property.1
    have positive : 0 < Nat.card B.val := Nat.card_pos
    have ncast : ((Nat.card B.val - 1 : ℕ) : ℝ) = (Nat.card B.val : ℝ)-1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have lower := tendsto_finsetSum Finset.univ (fun i _ => stable (quotientByMarkedElement B i))
    have changed := (((stable B).add lower).div_const (Nat.card B.val : ℝ)).sub (stable B)
    have mass : (1+((Nat.card B.val : ℝ)-1))/(Nat.card B.val : ℝ)-1 = 0 := by
      field_simp [show (Nat.card B.val : ℝ) ≠ 0 by exact_mod_cast positive.ne']
      ring
    simpa [changedQuadraticOntoMean,ncast,mass] using changed
  · intro balance p _ hp C hC hc
    let size (B : FinitePrimeTarget p) := Nat.card B.val
    have positive (B : FinitePrimeTarget p) : 0 < size B := by
      let : Finite B.val := B.property.1
      exact Nat.card_pos
    have identity (B : FinitePrimeTarget p) (X : ℕ) :
        (size B : ℝ)*changedQuadraticOntoMean B X =
        quadraticOntoMean B.val X + ∑ i, quadraticOntoMean (quotientByMarkedElement B i).val X := by
      have nz : (Nat.card B.val : ℝ) ≠ 0 := by exact_mod_cast (positive B).ne'
      dsimp only [size,changedQuadraticOntoMean]
      field_simp [nz]
    apply surjection_means_of_zero_change size quotientByMarkedElement positive marked_quotient_smaller
      (fun B => quadraticOntoMean B.val) changedQuadraticOntoMean
      (fun B h => @one_target_mean B.val B.property.1 h) identity (balance p hp) ⟨C,hC,hc⟩

theorem exact_quadratic_of_prime_change_balance (h : QuadraticPrimeChangeBalance) :
    type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture :=
  quadratic_limit_from_ordinary_moments (ordinary_moments_iff_prime_change.mpr h)

end Syxtek.CohenLenstra
