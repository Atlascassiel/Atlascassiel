import CohenLenstra.SparseRankTests
import CohenLenstra.ThreeTorsionLimit

/-! # Rank tightness on the exact discriminant sample from a bounded torsion mean -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField Topology

private abbrev RankFields (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance {X : ℕ} (d : RankFields X) : Fact (Squarefree (d:ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance {X : ℕ} (d : RankFields X) : Fact ((d:ℤ) ≠ 1) := by
  have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev RankClass {X : ℕ} (d : RankFields X) := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d:ℤ) 0))

private noncomputable abbrev killedSize (p : ℕ) {X : ℕ} (d : RankFields X) :=
  Nat.card (powMonoidHom p : RankClass d →* RankClass d).ker

private noncomputable def scoreRank (p : ℕ) {X : ℕ} (d : RankFields X) := Nat.log p (killedSize p d)

private theorem score_power (p : ℕ) [Fact p.Prime] {X : ℕ} (d : RankFields X) :
    p^(scoreRank p d) = killedSize p d := by
  let K := (powMonoidHom p : RankClass d →* RankClass d).ker
  have hK : IsPGroup p K := by
    intro x
    refine ⟨1,Subtype.ext ?_⟩
    simpa using (show x.val^p=1 from x.property)
  obtain ⟨j,hj⟩ := hK.exists_card_eq
  change p^(Nat.log p (Nat.card K))=Nat.card K
  rw [hj,Nat.log_pow (Fact.out : p.Prime).one_lt]

private theorem field_rank_frequency_sum (p : ℕ) [Fact p.Prime] (r X : ℕ) :
    firstRankFrequency p r X =
      (∑ d : RankFields X, if scoreRank p d = r then (1:ℝ) else 0) /
        (imagQuadRadicandsUpTo X).card := by
  let B (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (powMonoidHom p : A →* A).ker = p^r
  have event (d : RankFields X) : (scoreRank p d = r) = B (d:ℤ) := by
    apply propext
    constructor
    · intro eq
      refine ⟨Fact.out,Fact.out,?_⟩
      simpa only [eq] using (score_power p d).symm
    · rintro ⟨_,_,h⟩
      have val : killedSize p d = p^r := h
      change Nat.log p (killedSize p d) = r
      rw [val,Nat.log_pow (Fact.out : p.Prime).one_lt]
  change (((imagQuadRadicandsUpTo X).filter B).card : ℝ) / _ = _
  simp_rw [event]
  have hc := congrArg Finset.card (Finset.filter_attach B (imagQuadRadicandsUpTo X))
  simp only [Finset.card_attach,Finset.card_map] at hc
  rw [Finset.sum_ite]
  simp [Finset.univ_eq_attach,hc]

noncomputable def fieldTorsionMean (p X : ℕ) : ℝ :=
  ((∑ d : RankFields X, killedSize p d : ℕ) : ℝ) / (imagQuadRadicandsUpTo X).card

/-- The upper tail at rank R is at most the mean p-torsion size divided by p^R. -/
theorem first_rank_markov_bound (p : ℕ) [Fact p.Prime] (R X : ℕ)
    (hX : 0 < (imagQuadRadicandsUpTo X).card) :
    |(∑ r ∈ Finset.range R, firstRankFrequency p r X)-1| ≤ fieldTorsionMean p X / (p:ℝ)^R := by
  let N : ℝ := (imagQuadRadicandsUpTo X).card
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast hX
  let good := ∑ d : RankFields X, if scoreRank p d < R then (1:ℝ) else 0
  let bad := ∑ d : RankFields X, if R ≤ scoreRank p d then (1:ℝ) else 0
  have total : good+bad=N := by
    have row (d : RankFields X) : (if scoreRank p d < R then (1:ℝ) else 0) +
        (if R ≤ scoreRank p d then (1:ℝ) else 0) = 1 := by split_ifs <;> norm_num <;> omega
    simp only [good,bad,←Finset.sum_add_distrib,row,Finset.sum_const,Finset.card_univ,
      Fintype.card_coe,nsmul_eq_mul,mul_one,N]
  have bp : 0 ≤ bad := Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have counted : (∑ r ∈ Finset.range R, firstRankFrequency p r X) = good/N := by
    simp_rw [field_rank_frequency_sum]
    rw [←Finset.sum_div,Finset.sum_comm]
    simp [good,N]
  have ppos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have torsionBound :
      bad*(p:ℝ)^R ≤ ∑ d : RankFields X, (killedSize p d : ℝ) := by
    dsimp only [bad]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d _
    split_ifs with hr
    · rw [one_mul,←score_power p d,Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) hr
    · simp
  rw [counted,abs_of_nonpos (sub_nonpos.mpr (div_le_one_of_le₀ (by linarith) hN.le))]
  have remainder : -(good/N-1) = bad/N := by field_simp [hN.ne']; linarith [total]
  rw [remainder]
  apply (le_div_iff₀ (pow_pos ppos R)).2
  rw [div_mul_eq_mul_div]
  unfold fieldTorsionMean
  rw [Nat.cast_sum]
  exact div_le_div_of_nonneg_right torsionBound hN.le

theorem rank_tight_of_bounded_torsion (p : ℕ) [Fact p.Prime] (M : ℝ)
    (hM : ∀ᶠ X in atTop, fieldTorsionMean p X ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ᶠ X in atTop,
      |(∑ r ∈ Finset.range R, firstRankFrequency p r X)-1| < ε := by
  intro ε hε
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have powLim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (lt_trans zero_lt_one hp).le) (inv_lt_one_of_one_lt₀ hp)
  have lim : Tendsto (fun R : ℕ => M / (p:ℝ)^R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,mul_zero] using powLim.const_mul M
  obtain ⟨R₀,hR₀⟩ := Metric.tendsto_atTop.mp lim ε hε
  refine ⟨R₀,fun R hR => ?_⟩
  filter_upwards [hM,eventually_ge_atTop 4] with X mean hX
  have hN : 0 < (imagQuadRadicandsUpTo X).card := by
    apply Finset.card_pos.mpr
    refine ⟨-1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,?_,?_⟩⟩
    · simp
    · have e : (NumberField.quadFundDisc (-1)).natAbs = 4 := by decide
      simpa only [e] using hX
  have err := hR₀ R hR
  rw [Real.dist_eq,sub_zero] at err
  exact (first_rank_markov_bound p R X hN).trans_lt
    ((div_le_div_of_nonneg_right mean (by positivity)).trans_lt ((le_abs_self _).trans_lt err))

/-- Davenport–Heilbronn supplies this input for the original p=3 field sample. -/
theorem three_rank_tight_of_mean_two (hDH : Tendsto
    (fun X => (threeTorsionSum X : ℝ) / (imagQuadRadicandsUpTo X).card) atTop (𝓝 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ᶠ X in atTop,
      |(∑ r ∈ Finset.range R, firstRankFrequency 3 r X)-1| < ε := by
  apply rank_tight_of_bounded_torsion 3 3
  exact hDH.eventually_le_const (by norm_num)

end Syxtek.CohenLenstra
