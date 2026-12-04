module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A quantitative error bound for replacing class-group surjection counts on exceptional fields. -/

public section

namespace CohenLenstraWork.SplitPrimeMomentError

/-- Counts of onto linear maps from an elementary quotient to a rank-k target are monotone. -/
theorem surjection_weight_mono (p k : ℕ) {a b : ℕ} (sizes : a ≤ b) :
    (∏ i ∈ Finset.range k, (a-p^i)) ≤ ∏ i ∈ Finset.range k, (b-p^i) :=
  Finset.prod_le_prod' fun _ _ => Nat.sub_le_sub_right sizes _

/-- Each of the k images has at most t possibilities. Subtraction in the product is natural. -/
theorem surjection_weight_le_power (p k t : ℕ) :
    (∏ i ∈ Finset.range k, (t-p^i)) ≤ t^k := by
  simpa using (Finset.prod_le_prod' (s:=Finset.range k) (fun i _ => Nat.sub_le t (p^i)))

/-- The total error is bounded by the number of exceptional sampled fields times their largest error. -/
theorem sum_error_on_exceptions {ι : Type*} [DecidableEq ι] (sample exceptional : Finset ι)
    (whole marked : ι → ℝ) (cap : ℝ)
    (agree : ∀ d ∈ sample, d ∉ exceptional → whole d = marked d)
    (bound : ∀ d ∈ sample ∩ exceptional, |whole d-marked d| ≤ cap) :
    |(∑ d ∈ sample, whole d) - ∑ d ∈ sample, marked d| ≤
      ((sample ∩ exceptional).card : ℝ)*cap := by
  have restrict : (∑ d ∈ sample ∩ exceptional, |whole d-marked d|) =
      ∑ d ∈ sample, |whole d-marked d| := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro d hd outside
    have good : d ∉ exceptional := fun bad => outside (Finset.mem_inter.mpr ⟨hd,bad⟩)
    simp [agree d hd good]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ d ∈ sample, (whole d-marked d)| ≤ ∑ d ∈ sample, |whole d-marked d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ sample ∩ exceptional, |whole d-marked d| := restrict.symm
    _ ≤ ∑ _ ∈ sample ∩ exceptional, cap := Finset.sum_le_sum bound
    _ = ((sample ∩ exceptional).card : ℝ)*cap := by simp

/-- The pointwise 0.3194 exponent leaves a power saving even for the three-generator weight. -/
theorem rank_three_rate {X : ℝ} (positive : 0 < X) :
    X^(1/100 : ℝ)*(X^(1597/5000 : ℝ))^3 / X = X^(-(159/5000 : ℝ)) := by
  rw [← Real.rpow_natCast (X^(1597/5000 : ℝ)) 3, ← Real.rpow_mul positive.le,
      ← Real.rpow_add positive]
  conv_lhs =>
    rhs
    rw [← Real.rpow_one X]
  rw [← Real.rpow_sub positive]
  norm_num

/-- Normalized rank-three counts differ by a negative power when the two arithmetic inputs hold. -/
theorem normalized_rank_three_error {ι : Type*} [DecidableEq ι] (sample exceptional : Finset ι)
    (whole marked : ι → ℝ) {X c K B : ℝ} (positive : 0 < X) (hc : 0 < c)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (population : c*X ≤ (sample.card : ℝ))
    (few : ((sample ∩ exceptional).card : ℝ) ≤ K*X^(1/100 : ℝ))
    (agree : ∀ d ∈ sample, d ∉ exceptional → whole d=marked d)
    (bound : ∀ d ∈ sample ∩ exceptional,
      |whole d-marked d| ≤ (B*X^(1597/5000 : ℝ))^3) :
    |(∑ d ∈ sample, whole d)/(sample.card : ℝ) - (∑ d ∈ sample, marked d)/(sample.card : ℝ)| ≤
      (K*B^3/c)*X^(-(159/5000 : ℝ)) := by
  have pop : 0 < (sample.card : ℝ) := (mul_pos hc positive).trans_le population
  have cap := pow_nonneg (mul_nonneg hB (Real.rpow_nonneg positive.le (1597/5000 : ℝ))) 3
  have top := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg positive.le (1/100 : ℝ))) cap
  have total := (sum_error_on_exceptions sample exceptional whole marked _ agree bound).trans
    (mul_le_mul_of_nonneg_right few cap)
  rw [← sub_div,abs_div,abs_of_pos pop]
  calc
    _ ≤ (K*X^(1/100 : ℝ))*(B*X^(1597/5000 : ℝ))^3/(sample.card : ℝ) :=
      (div_le_div_iff_of_pos_right pop).mpr total
    _ ≤ (K*X^(1/100 : ℝ))*(B*X^(1597/5000 : ℝ))^3/(c*X) :=
      div_le_div_of_nonneg_left top (mul_pos hc positive) population
    _ = (K*B^3/c)*(X^(1/100 : ℝ)*(X^(1597/5000 : ℝ))^3/X) := by
      simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
      ring
    _ = _ := by rw [rank_three_rate positive]

end CohenLenstraWork.SplitPrimeMomentError

#print axioms CohenLenstraWork.SplitPrimeMomentError.surjection_weight_mono
#print axioms CohenLenstraWork.SplitPrimeMomentError.surjection_weight_le_power
#print axioms CohenLenstraWork.SplitPrimeMomentError.sum_error_on_exceptions
#print axioms CohenLenstraWork.SplitPrimeMomentError.rank_three_rate
#print axioms CohenLenstraWork.SplitPrimeMomentError.normalized_rank_three_error
