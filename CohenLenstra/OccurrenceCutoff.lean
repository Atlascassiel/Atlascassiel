import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Relating the Cohen–Lenstra frequency to the first absolute fundamental
discriminant at which the cumulative count reaches a given integer. -/

namespace Syxtek.CohenLenstra.OccurrenceCutoff

open CohenLenstraHeuristics Filter
open scoped Classical Topology

private theorem neighboring_limits {B : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun k : ℕ => (B k : ℝ) / k) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => (B (k-1) : ℝ) / k) atTop (𝓝 a) ∧
    Tendsto (fun k : ℕ => (B (k+1) : ℝ) / k) atTop (𝓝 a) := by
  have iz : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have minus : Tendsto (fun k : ℕ => ((k-1 : ℕ) : ℝ) / k) atTop (𝓝 1) := by
    have v := one.sub iz
    simp only [sub_zero] at v
    apply v.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Nat.cast_sub hk, Nat.cast_one]
    have nk : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  have plus : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ) / k) atTop (𝓝 1) := by
    have v := one.add iz
    simp only [add_zero] at v
    apply v.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    push_cast
    have nk : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
  constructor
  · have v := (h.comp (tendsto_sub_atTop_nat 1)).mul minus
    rw [mul_one] at v
    apply v.congr'
    filter_upwards [eventually_ge_atTop 2] with k hk
    change (B (k-1) : ℝ) / (k-1 : ℕ) * (((k-1 : ℕ) : ℝ) / k) = _
    have nz : ((k-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k-1 ≠ 0)
    rw [← mul_div_assoc, div_mul_cancel₀ _ nz]
  · have v := (h.comp (tendsto_add_atTop_nat 1)).mul plus
    rw [mul_one] at v
    apply v.congr'
    filter_upwards [eventually_ge_atTop 2] with k hk
    change (B (k+1) : ℝ) / (k+1 : ℕ) * (((k+1 : ℕ) : ℝ) / k) = _
    have nz : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← mul_div_assoc, div_mul_cancel₀ _ nz]

private theorem ratio_from_bracket {B f : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun k : ℕ => (B k : ℝ) / k) atTop (𝓝 a))
    (hf : Tendsto f atTop atTop)
    (bounds : ∀ᶠ n : ℕ in atTop, B (f n - 1) ≤ n ∧ n ≤ B (f n + 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) / f n) atTop (𝓝 a) := by
  obtain ⟨lo, hi⟩ := neighboring_limits h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lo.comp hf) (hi.comp hf)
  · filter_upwards [bounds] with n hₙ
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hₙ.1) (Nat.cast_nonneg _)
  · filter_upwards [bounds] with n hₙ
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hₙ.2) (Nat.cast_nonneg _)

/-- A positive density is equivalent to reciprocal linear growth of the
least cutoffs. The count may have plateaus or jumps larger than one. -/
theorem density_iff_cutoff {C T : ℕ → ℕ} {a : ℝ} (ha : a ≠ 0)
    (reaches : ∀ n X, T n ≤ X ↔ n ≤ C X) :
    Tendsto (fun X : ℕ => (C X : ℝ) / X) atTop (𝓝 a) ↔
      Tendsto (fun n : ℕ => (T n : ℝ) / n) atTop (𝓝 a⁻¹) := by
  have ct : Tendsto C atTop atTop := tendsto_atTop.mpr (by
    intro n
    filter_upwards [eventually_ge_atTop (T n)] with X hX
    exact (reaches n X).mp hX)
  have tt : Tendsto T atTop atTop := tendsto_atTop.mpr (by
    intro X
    filter_upwards [eventually_ge_atTop (C X + 1)] with n hn
    by_contra! h
    have := (reaches n X).mp h.le
    omega)
  constructor
  · intro h
    have b : ∀ᶠ n : ℕ in atTop, C (T n - 1) ≤ n ∧ n ≤ C (T n + 1) := by
      filter_upwards [tt.eventually (eventually_ge_atTop 1)] with n hn
      refine ⟨?_, (reaches n (T n + 1)).mp (by omega)⟩
      by_contra! hv
      have := (reaches n (T n - 1)).mpr hv.le
      omega
    simpa only [inv_div] using (ratio_from_bracket h tt b).inv₀ ha
  · intro h
    have b : ∀ᶠ X : ℕ in atTop, T (C X - 1) ≤ X ∧ X ≤ T (C X + 1) := by
      apply Eventually.of_forall
      intro X
      refine ⟨(reaches _ X).mpr (by omega), ?_⟩
      by_contra! hv
      have := (reaches (C X+1) X).mp hv.le
      omega
    simpa only [inv_div, inv_inv] using (ratio_from_bracket h ct b).inv₀ (inv_ne_zero ha)

noncomputable def groupCount (p : ℕ) (G : Type*) [CommGroup G] (X : ℕ) : ℕ :=
  ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card

theorem groupCount_mono (p : ℕ) (G : Type*) [CommGroup G] : Monotone (groupCount p G) := by
  intro X Y hXY
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hd, iso⟩ := Finset.mem_filter.mp hd
  obtain ⟨interval, sf, disc⟩ := Finset.mem_filter.mp hd
  obtain ⟨left, right⟩ := Finset.mem_Icc.mp interval
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, right⟩, sf, disc.trans hXY⟩, iso⟩

/-- The least absolute discriminant bound that includes at least n occurrences. -/
noncomputable def firstCutoff {p : ℕ} {G : Type*} [CommGroup G]
    (occurs : ∀ n, ∃ X, n ≤ groupCount p G X) (n : ℕ) : ℕ :=
  Nat.find (occurs n)

theorem firstCutoff_le {p : ℕ} {G : Type*} [CommGroup G]
    (occurs : ∀ n, ∃ X, n ≤ groupCount p G X) (n X : ℕ) :
    firstCutoff occurs n ≤ X ↔ n ≤ groupCount p G X := by
  constructor
  · intro h
    exact (Nat.find_spec (occurs n)).trans (groupCount_mono p G h)
  · intro hn
    exact Nat.find_le (p := fun Y => n ≤ groupCount p G Y) hn

/-- The sample-density hypothesis is the squarefree fundamental-discriminant
count. The result uses both the numerator and denominator from the exact
upstream statement. -/
theorem exact_frequency_iff_firstCutoff {p : ℕ} {G : Type*} [CommGroup G]
    (occurs : ∀ n, ∃ X, n ≤ groupCount p G X) {w s : ℝ} (hw : 0 < w) (hs : 0 < s)
    (sample : Tendsto (fun X : ℕ => ((imagQuadRadicandsUpTo X).card : ℝ) / X)
      atTop (𝓝 s)) :
    Tendsto (fun X : ℕ => (groupCount p G X : ℝ) / (imagQuadRadicandsUpTo X).card)
      atTop (𝓝 w) ↔
    Tendsto (fun n : ℕ => (firstCutoff occurs n : ℝ) / n) atTop (𝓝 (w*s)⁻¹) := by
  rw [← density_iff_cutoff (mul_pos hw hs).ne' (firstCutoff_le occurs)]
  constructor
  · intro h
    apply (h.mul sample).congr'
    filter_upwards [sample.eventually (lt_mem_nhds hs)] with X pos
    have nz : ((imagQuadRadicandsUpTo X).card : ℝ) ≠ 0 := by
      intro bad
      simp [bad] at pos
    change (groupCount p G X : ℝ) / (imagQuadRadicandsUpTo X).card *
      (((imagQuadRadicandsUpTo X).card : ℝ) / X) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ nz]
  · intro h
    have v := h.div sample hs.ne'
    rw [mul_div_cancel_right₀ _ hs.ne'] at v
    apply v.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    have nx : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    exact div_div_div_cancel_right₀ nx _ _

end Syxtek.CohenLenstra.OccurrenceCutoff
