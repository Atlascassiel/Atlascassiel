import QuadraticClassNumberIdentity

/-!
# Finite Fourier tests for the remaining class-number law

Each divisibility test in the registered average is a full additive
character sum. The residuals of the proposed averages determine the
errors in every finite cumulative valuation frequency by an exact
geometric recursion.
-/

namespace CohenLenstraWork.QuadraticExcessFinitePrecision

open ZMod Finset
open NumberField CohenLenstraWork.QuadraticExcessFirstMoment CohenLenstraWork.HalfPeriodMoment
open CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.QuadraticClassNumberIdentity
open scoped NumberField

noncomputable def divisorAverage (m n : ℕ) [NeZero m] : ℂ :=
  (∑ a : ZMod m, stdAddChar (a * (n : ZMod m))) / (m : ℂ)

theorem divisor_average_exact (m n : ℕ) [NeZero m] :
    divisorAverage m n = if m ∣ n then 1 else 0 := by
  rw [divisorAverage,AddChar.sum_mulShift _ (isPrimitive_stdAddChar m)]
  by_cases h : m ∣ n <;> simp [ZMod.natCast_eq_zero_iff,h,NeZero.ne (m : ℂ)]

theorem corrected_average (c m h : ℕ) [NeZero c] [NeZero m] :
    divisorAverage (c*m) (c*h) = divisorAverage m h := by
  simp only [divisor_average_exact,Nat.mul_dvd_mul_iff_left (NeZero.pos c)]

theorem registered_divisor_average (d : ℤ) (hs : Squarefree d) (hd : d < 0)
    (m : ℕ) [NeZero m] :
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨by omega⟩
    letI : NeZero (registeredFactor d) := ⟨by unfold registeredFactor; split_ifs <;> decide⟩
    let D := quadFundDisc d
    divisorAverage (registeredFactor d*m) (excess D.natAbs (symbol D)).natAbs =
      divisorAverage m (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))) := by
  let _ : Fact (Squarefree d) := ⟨hs⟩
  let _ : Fact (d ≠ 1) := ⟨by omega⟩
  let _ : NeZero (registeredFactor d) := ⟨by unfold registeredFactor; split_ifs <;> decide⟩
  let D := quadFundDisc d
  let h := Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))
  have equal : (excess D.natAbs (symbol D)).natAbs = registeredFactor d*h := by
    simpa only [D,h,excess,symbol,Nat.add_one_ne_zero,if_false,atTwo,registeredFactor] using
      registered_class_number_identity d hs hd
  change divisorAverage (registeredFactor d*m) (excess D.natAbs (symbol D)).natAbs = divisorAverage m h
  rw [equal,corrected_average]

/-- The difference between observed and predicted left sides in the H2 test. -/
def residual (p : ℝ) (F T : ℕ → ℝ) (j : ℕ) : ℝ :=
  p*(F (j+1)-T (j+1)) - (F j-T j)

theorem cumulative_error (p : ℝ) (F T : ℕ → ℝ) (h0 : F 0=T 0) (n : ℕ) :
    p^n*(F n-T n) = ∑ j ∈ range n, p^j * residual p F T j := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ,← ih,pow_succ,residual]
    ring

theorem cumulative_error_bound (p : ℝ) (hp : 1<p) (F T : ℕ → ℝ) (h0 : F 0=T 0)
    (eps : ℝ) (n : ℕ) (bound : ∀ j<n, |residual p F T j| ≤ eps) :
    (p-1)*p^n*|F n-T n| ≤ (p^n-1)*eps := by
  have pp : 0 ≤ p := by linarith
  have E := congrArg abs (cumulative_error p F T h0 n)
  rw [abs_mul,abs_of_nonneg (pow_nonneg pp n)] at E
  have H : p^n*|F n-T n| ≤ (∑ j ∈ range n, p^j)*eps := by
    rw [E,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ by
      rw [abs_mul,abs_of_nonneg (pow_nonneg pp j)]
      exact mul_le_mul_of_nonneg_left (bound j (mem_range.mp hj)) (pow_nonneg pp j))
  have pos : 0 ≤ p-1 := by linarith
  calc
    (p-1)*p^n*|F n-T n| = (p-1)*(p^n*|F n-T n|) := by ring
    _ ≤ (p-1)*((∑ j ∈ range n, p^j)*eps) := mul_le_mul_of_nonneg_left H pos
    _ = (p^n-1)*eps := by rw [← mul_assoc,mul_comm (p-1),geom_sum_mul]

end CohenLenstraWork.QuadraticExcessFinitePrecision
