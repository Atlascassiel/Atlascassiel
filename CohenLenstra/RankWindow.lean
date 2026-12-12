import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Detecting two or more independent classes. K below is the number of
exceptionally small nonidentity classes, counted with their orientations.
The geometric bounds and the counts of ideal representatives are inputs. -/
namespace Syxtek.RankWindow

def pairs (j : ℕ) : ℝ := ((3:ℝ)^j - 1)*(3^j - 3)

theorem nonneg (j : ℕ) : 0 ≤ pairs j := by
  cases j with
  | zero => norm_num [pairs]
  | succ i =>
    unfold pairs
    rw [pow_succ]
    have h : (1:ℝ) ≤ 3^i := one_le_pow₀ (by norm_num)
    exact mul_nonneg (by linarith) (by linarith)

theorem gap (j : ℕ) : 9 * pairs j ≤ pairs (j+1) := by
  unfold pairs
  rw [pow_succ]
  have h : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
  linarith

theorem positive (j : ℕ) (hj : 0 < j) : 0 < pairs (j+1) := by
  have ht : (3:ℝ)^1 ≤ 3^j := pow_le_pow_right₀ (by norm_num) hj
  unfold pairs
  rw [pow_succ]
  norm_num at ht
  exact mul_pos (by linarith) (by linarith)

theorem increasing : Monotone pairs := by
  apply monotone_nat_of_le_succ
  intro j
  linarith [gap j, nonneg j]

theorem threshold (r j : ℕ) (hj : 0 < j) (z : ℝ)
    (lo : pairs r ≤ 4*z) (hi : z ≤ 2*pairs r) :
    2*pairs j < z ↔ j < r := by
  constructor
  · intro h
    by_contra! hr
    linarith [increasing hr]
  · intro h
    have hr := increasing (show j+1 ≤ r from h)
    linarith [positive j hj, gap j]

noncomputable def weight (z : ℝ) (j : ℕ) : ℝ :=
  if 0 < j ∧ 2*pairs j < z then 2*(3:ℝ)^j else 0

noncomputable def score (z : ℝ) (J : ℕ) : ℝ := ∑ j ∈ Finset.range J, weight z j

theorem sum_positive (r : ℕ) :
    (∑ j ∈ Finset.range r, if 0 < j then 2*(3:ℝ)^j else 0) = max (3^r - 3 : ℝ) 0 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    cases r with
    | zero => norm_num
    | succ k =>
      have h : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
      rw [if_pos (Nat.succ_pos k), pow_succ _ (k+1), pow_succ _ k, max_eq_left (by linarith), max_eq_left (by linarith)]
      ring

theorem exact_score (r J : ℕ) (hJ : r ≤ J) (z : ℝ)
    (lo : pairs r ≤ 4*z) (hi : z ≤ 2*pairs r) :
    score z J = max (3^r - 3 : ℝ) 0 := by
  unfold score
  rw [← sum_positive r]
  symm
  calc
    _ = ∑ j ∈ Finset.range r, weight z j := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hp : 0 < j
      · have h := (threshold r j hp z lo hi).mpr (Finset.mem_range.mp hj)
        simp [weight,hp,h]
      · simp [weight,hp]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hJ)
      intro j _ hn
      by_cases hp : 0 < j
      · have h := (threshold r j hp z lo hi).not.mpr (by simpa using hn)
        simp [weight,h]
      · simp [weight,hp]

theorem coarse_score (r J : ℕ) (z : ℝ) (hi : z ≤ 1024*pairs r) :
    0 ≤ score z J ∧ score z J ≤ 27*(3:ℝ)^r := by
  have large : z ≤ 2*pairs (r+3) := by
    linarith [nonneg r,gap r,gap (r+1),gap (r+2)]
  constructor
  · unfold score
    apply Finset.sum_nonneg
    intro j _
    unfold weight
    split <;> positivity
  · calc
      score z J ≤ ∑ j ∈ Finset.range J, (if j < r+3 then 2*(3:ℝ)^j else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j < r+3
        · rw [if_pos hj]
          unfold weight
          split
          · exact le_rfl
          · positivity
        · have h : ¬ 2*pairs j < z := by
            linarith [increasing (le_of_not_gt hj)]
          simp [weight,h,hj]
      _ ≤ ∑ j ∈ Finset.range (r+3), 2*(3:ℝ)^j := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intros
          positivity
      _ ≤ 27*(3:ℝ)^r := by
        rw [← Finset.mul_sum]
        have h := geom_sum_mul (3:ℝ) (r+3)
        rw [pow_add] at h
        linarith

theorem good_mix (P b z : ℝ) (hp : 0 ≤ P) (hb : 25000*b ≤ P)
    (lo : 3*(P-b) ≤ 10*z) (hi : 5*z ≤ 9*(P-b)+5120*b) :
    P ≤ 4*z ∧ z ≤ 2*P := by
  constructor <;> linarith

/-- The contribution of fields with many short classes only costs
a constant times the total number of short classes. -/
theorem error_by_class (r J : ℕ) (hJ : r ≤ J) (z K : ℝ) (hk : 0 ≤ K)
    (hi : z ≤ 1024*pairs r)
    (ok : 100000*K ≤ 3^r-1 → pairs r ≤ 4*z ∧ z ≤ 2*pairs r) :
    |score z J - max (3^r - 3 : ℝ) 0| ≤ 5400000*K := by
  by_cases h : 100000*K ≤ 3^r-1
  · rw [exact_score r J hJ z (ok h).1 (ok h).2, sub_self, abs_zero]
    positivity
  by_cases hr : r=0
  · subst r
    norm_num [pairs] at hi
    have hz : score z J = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h : ¬ 2*pairs j < z := by linarith [nonneg j]
      simp [weight,h]
    rw [hz]
    norm_num
    positivity
  have ht := coarse_score r J z hi
  have hn : (3:ℝ)^1 ≤ 3^r := pow_le_pow_right₀ (by norm_num) (Nat.pos_of_ne_zero hr)
  norm_num at hn
  rw [max_eq_left (by linarith : (0:ℝ) ≤ 3^r - 3)]
  exact abs_le.mpr (by constructor <;> linarith)

theorem total_error {ι : Type*} (s : Finset ι) (r : ι → ℕ) (J : ℕ) (z K : ι → ℝ)
    (h : ∀ i ∈ s, r i ≤ J ∧ 0 ≤ K i ∧ z i ≤ 1024*pairs (r i) ∧
       (100000*K i ≤ 3^(r i)-1 → pairs (r i) ≤ 4*z i ∧ z i ≤ 2*pairs (r i))) :
    |(∑ i ∈ s, score (z i) J) - ∑ i ∈ s, max (3^(r i) - 3 : ℝ) 0| ≤
      5400000 * ∑ i ∈ s, K i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨a,b,c,d⟩ := h i hi
  exact error_by_class (r i) J a (z i) (K i) b c d

/-- If the projected lattice contains an element of squared length L
whose image has norm one, a long first LLL vector is impossible.
Here N is the squared length of that first vector. -/
theorem equal_classes_cut (N L M R : ℝ) (hn : 0 ≤ N) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (h₁ : N ≤ 4*M^2*L) (h₂ : N*L ≤ 12*R^2) :
    N ≤ 7*M*R := by
  have hh : N^2 ≤ 48*M^2*R^2 := by
    calc
      _ = N*N := by ring
      _ ≤ N*(4*M^2*L) := mul_le_mul_of_nonneg_left h₁ hn
      _ = 4*M^2*(N*L) := by ring
      _ ≤ 4*M^2*(12*R^2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  nlinarith [show 0 ≤ M*R by positivity, sq_nonneg (M*R)]

end Syxtek.RankWindow
