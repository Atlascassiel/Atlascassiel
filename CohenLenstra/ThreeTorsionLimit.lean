import CohenLenstra.OrderAndShape
import CohenLenstra.TorsionCounts

/-!
# The trivial 3-Sylow case and the excess above three

On the exact discriminant sample of the pinned conjecture, the known
Davenport–Heilbronn mean implies that the trivial-group density is
equivalent to a limit for the excess 3-torsion. The mean theorem is an
explicit mathematical hypothesis here.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

private abbrev Sample (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance {X : ℕ} (d : Sample X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance {X : ℕ} (d : Sample X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev sampleClass {X : ℕ} (d : Sample X) :=
  ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

private noncomputable abbrev torsion {X : ℕ} (d : Sample X) :=
  Nat.card (powMonoidHom 3 : sampleClass d →* sampleClass d).ker

noncomputable def threeTorsionSum (X : ℕ) : ℕ := ∑ d : Sample X, torsion d

noncomputable def threeExcessSum (X : ℕ) : ℕ := ∑ d : Sample X, (torsion d - 3)

noncomputable def trivialCount (X : ℕ) : ℕ :=
  ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 Unit)).card

private lemma trivial_iff {X : ℕ} (d : Sample X) :
    HasQuadPSylowIso 3 Unit (d : ℤ) ↔ ¬ 3 ∣ Nat.card (sampleClass d) := by
  have hzero : Nat.card (sampleClass d) ≠ 0 := Nat.card_pos.ne'
  have hval : (Nat.card (sampleClass d)).factorization 3 = 0 ↔ ¬ 3 ∣ Nat.card (sampleClass d) := by
    rw [Nat.factorization_eq_zero_iff]
    have hp : Nat.Prime 3 := by decide
    tauto
  constructor
  · intro h
    obtain ⟨_, _, hv⟩ :=
      OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.valuation_of_iso h
    exact hval.mp (by simpa using hv)
  · intro h
    have hG : IsPGroup 3 Unit := fun x => ⟨0, Subsingleton.elim _ _⟩
    apply OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.iso_of_small_order
      hG (Or.inl (by simp)) (Fact.out : Squarefree (d : ℤ)) (Fact.out : (d : ℤ) ≠ 1)
    simpa using hval.mpr h

lemma three_discriminant_identity (X : ℕ) :
    threeTorsionSum X + 2 * trivialCount X =
      3 * (imagQuadRadicandsUpTo X).card + threeExcessSum X := by
  classical
  have hc : ((Finset.univ : Finset (Sample X)).filter
      (fun d => ¬ 3 ∣ Nat.card (sampleClass d))).card = trivialCount X := by
    rw [Finset.filter_congr (fun d _ => (trivial_iff d).symm)]
    rw [Finset.univ_eq_attach]
    have h := congrArg Finset.card
      (Finset.filter_attach (HasQuadPSylowIso 3 Unit) (imagQuadRadicandsUpTo X))
    simpa only [Finset.card_map, Finset.card_attach, trivialCount] using h
  have H := three_moment_remainder (Finset.univ : Finset (Sample X)) (fun d => sampleClass d)
  simpa only [hc, Finset.card_univ, Fintype.card_coe, threeTorsionSum, threeExcessSum, torsion]
    using H

private lemma sample_nonempty {X : ℕ} (hx : 4 ≤ X) : 0 < (imagQuadRadicandsUpTo X).card := by
  apply Finset.card_pos.mpr
  refine ⟨-1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_, ?_⟩⟩
  · simp
  · have h : (NumberField.quadFundDisc (-1)).natAbs = 4 := by decide
    simpa only [h] using hx

/-- The arithmetic input is the mean 3-torsion size on these same fields.
Specialize c to cohenLenstraWeight 3 0 Unit for the exact conjectured limit. -/
theorem trivial_three_limit_iff (c : ℝ)
    (hDH : Tendsto (fun X => (threeTorsionSum X : ℝ) / (imagQuadRadicandsUpTo X).card)
      atTop (nhds 2)) :
    Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 Unit)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds c) ↔
    Tendsto (fun X => (threeExcessSum X : ℝ) / (imagQuadRadicandsUpTo X).card)
      atTop (nhds (2*c - 1)) := by
  let t (X : ℕ) : ℝ := (threeTorsionSum X : ℝ) / (imagQuadRadicandsUpTo X).card
  let e (X : ℕ) : ℝ := (threeExcessSum X : ℝ) / (imagQuadRadicandsUpTo X).card
  let f (X : ℕ) : ℝ := (trivialCount X : ℝ) / (imagQuadRadicandsUpTo X).card
  change Tendsto t atTop (nhds 2) at hDH
  change Tendsto f atTop (nhds c) ↔ Tendsto e atTop (nhds (2*c-1))
  have hfin : ∀ᶠ X in atTop, t X + 2 * f X = 3 + e X := by
    filter_upwards [eventually_ge_atTop 4] with X hX
    have hn : ((imagQuadRadicandsUpTo X).card : ℝ) ≠ 0 := by exact_mod_cast (sample_nonempty hX).ne'
    have H : (threeTorsionSum X : ℝ) + 2*(trivialCount X : ℝ) =
        3*((imagQuadRadicandsUpTo X).card : ℝ) + (threeExcessSum X : ℝ) := by
      exact_mod_cast three_discriminant_identity X
    dsimp [t, f, e]
    field_simp [hn]
    linarith
  constructor
  · intro h
    have hlim : Tendsto (fun X => t X + 2*f X - 3) atTop (nhds (2 + 2*c - 3)) :=
      (hDH.add (h.const_mul 2)).sub_const 3
    rw [show 2 + 2*c - 3 = 2*c-1 by ring] at hlim
    apply hlim.congr'
    filter_upwards [hfin] with X H
    linarith
  · intro h
    have hlim : Tendsto (fun X => (3 + e X - t X)/2) atTop (nhds ((3+(2*c-1)-2)/2)) :=
      ((h.const_add 3).sub hDH).div_const 2
    rw [show (3+(2*c-1)-2)/2 = c by ring] at hlim
    apply hlim.congr'
    filter_upwards [hfin] with X H
    linarith

end Syxtek.CohenLenstra
