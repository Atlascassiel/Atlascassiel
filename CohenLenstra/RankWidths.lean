import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Selecting the width separately at each field. The shared exception
count and the comparison at the reference width are hypotheses. -/
namespace Syxtek.RankWidths

theorem clip (W T c U B : ℝ) (hU : 3 ≤ U) (hc : U-3 ≤ c)
    (hw : |W-max (T-3) 0| ≤ B) :
    |min W c-max (T-3) 0| ≤ B+max (T-U) 0 := by
  obtain ⟨l,r⟩ := abs_le.mp hw
  have hb : 0 ≤ B := le_trans (abs_nonneg _) hw
  have ht := le_max_left (T-U) 0
  have hn := le_max_right (T-U) 0
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_min_iff]
    constructor
    · linarith
    · rcases max_choice (T-3) (0:ℝ) with e|e <;> linarith
  · linarith [min_le_left W c]

theorem ref_excess (U T z K : ℝ) (hu : 0 ≤ U) (hz : 0 ≤ z) (hk : 0 ≤ K)
    (h : U ≤ T → 4*U*T ≤ 27*z+450000*U*K) :
    4*U*max (T-U) 0 ≤ 27*z+450000*U*K := by
  rcases le_total U T with e|e
  · rw [max_eq_left (sub_nonneg.mpr e)]
    nlinarith [h e]
  · rw [max_eq_right (sub_nonpos.mpr e),mul_zero]
    positivity

theorem clipped_error (U T z K W c : ℝ) (hu : 9 ≤ U) (hc : U-3 ≤ c)
    (hz : 0 ≤ z) (hk : 0 ≤ K)
    (h : U ≤ T → 4*U*T ≤ 27*z+450000*U*K)
    (hw : |W-max (T-3) 0| ≤ 5400000*K) :
    4*U*|min W c-max (T-3) 0| ≤ 27*z+22050000*U*K := by
  have e := clip W T c U _ (by linarith) hc hw
  have f := ref_excess U T z K (by linarith) hz hk h
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ 4*U by linarith)]

theorem selected {α β : Type*} (s : Finset α) (t : α → Finset β)
    (pick : α → β) (W : α → β → ℝ) (E B : α → ℝ)
    (hw : ∀ i ∈ s, ∀ r ∈ t i, |W i r-E i| ≤ B i)
    (ha : ∀ i ∈ s, pick i ∈ t i) :
    ∑ i ∈ s, |W i (pick i)-E i| ≤ ∑ i ∈ s, B i :=
  Finset.sum_le_sum (fun i hi => hw i hi (pick i) (ha i hi))

theorem maximum {α : Type*} (s : Finset α) (hs : s.Nonempty) (W : α → ℝ)
    (E B : ℝ) (h : ∀ i ∈ s, |W i-E| ≤ B) :
    |s.sup' hs W-E| ≤ B := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' hs W
  rw [e]
  exact h i hi

theorem spread (a b E B : ℝ) (ha : |a-E| ≤ B) (hb : |b-E| ≤ B) :
    |a-b| ≤ 2*B := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem threshold_gap (j a b : ℕ) (h : a ≤ j) (k : j < b) :
    2*(3:ℝ)^j ≤ |(3^a-3)-(3^b-3)| := by
  have l : (3:ℝ)^a ≤ 3^j := pow_le_pow_right₀ (by norm_num) h
  have r : (3:ℝ)^(j+1) ≤ 3^b := pow_le_pow_right₀ (by norm_num) k
  rw [pow_succ] at r
  linarith [neg_le_abs ((3:ℝ)^a-3-(3^b-3))]

theorem high_gap (j a b : ℕ) (h : j < a) (k : b ≤ j) :
    2*(3:ℝ)^j ≤ |(3^a-3)-(3^b-3)| := by
  rw [abs_sub_comm]
  exact threshold_gap j b a k h

theorem disputed {α : Type*} (s : Finset α) (j : ℕ) (B : α → ℝ)
    (h : ∀ i ∈ s, ∃ a b : ℕ,
      (a ≤ j ∧ j < b ∨ j < a ∧ b ≤ j) ∧ |((3:ℝ)^a-3)-(3^b-3)| ≤ B i) :
    (s.card:ℝ)*(2*3^j) ≤ ∑ i ∈ s, B i := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨a,b,H,e⟩ := h i hi
  rcases H with ⟨x,y⟩|⟨x,y⟩
  · exact (threshold_gap j a b x y).trans e
  · exact (high_gap j a b x y).trans e

theorem range_weight (i n : ℕ) :
    (∑ j ∈ Finset.range n, 2*(3:ℝ)^(i+j)) =
    (3^(i+n)-3)-(3^i-3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, pow_succ]
    ring

theorem range_disputes (i n : ℕ) (E B : ℝ)
    (hl : |((3:ℝ)^i-3)-E| ≤ B) (hh : |((3:ℝ)^(i+n)-3)-E| ≤ B) :
    ∑ j ∈ Finset.range n, 2*(3:ℝ)^(i+j) ≤ 2*B := by
  rw [range_weight]
  exact (le_abs_self _).trans (spread _ _ _ _ hh hl)

theorem all_disputes {α : Type*} (s : Finset α) (i n : α → ℕ) (E B : α → ℝ)
    (hl : ∀ a ∈ s, |((3:ℝ)^(i a)-3)-E a| ≤ B a)
    (hh : ∀ a ∈ s, |((3:ℝ)^(i a+n a)-3)-E a| ≤ B a) :
    (∑ a ∈ s, ∑ j ∈ Finset.range (n a), 2*(3:ℝ)^(i a+j)) ≤ 2*∑ a ∈ s, B a := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  exact fun a ha => range_disputes (i a) (n a) _ _ (hl a ha) (hh a ha)

end Syxtek.RankWidths
