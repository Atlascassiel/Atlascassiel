import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Discrete bounds for the discarded thresholds and the large-torsion
fields. B is the integer scale R^3, viewed as a real. The analytic
bounds on available roots and short classes are separate inputs. -/
namespace Syxtek.RankTail

def pairs (j : ℕ) : ℝ := ((3:ℝ)^j-1)*(3^j-3)

def cost (B : ℝ) (j : ℕ) : ℝ := 2*B*pairs j + 1

noncomputable def tail (B N : ℝ) (j n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    if cost B (j+i) ≤ N then 2*(3:ℝ)^(j+i) else 0

theorem discrete (B N : ℕ) (j : ℕ) :
    cost B j ≤ N ↔ 2*(B:ℝ)*pairs j < N := by
  let y : ℤ := 2*(B:ℤ)*((3:ℤ)^j-1)*(3^j-3)
  have e : (y : ℝ) = 2*(B:ℝ)*pairs j := by
    simp only [y,pairs]
    push_cast
    ring
  unfold cost
  rw [← e]
  exact_mod_cast (show y+1 ≤ (N:ℤ) ↔ y < N by omega)

theorem geom_growth (B : ℝ) (hB : 1 ≤ B) (j : ℕ) (hj : 2 ≤ j) :
    4 * cost B j ≤ cost B (j+1) := by
  have h : (9:ℝ) ≤ 3^j := by
    rw [show (9:ℝ) = 3^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hj
  have hp : 48 ≤ pairs j := by
    unfold pairs
    nlinarith
  have hg : 9*pairs j ≤ pairs (j+1) := by
    unfold pairs
    rw [pow_succ]
    linarith
  have hb : 0 ≤ B := by linarith
  unfold cost
  nlinarith [mul_le_mul_of_nonneg_left hp hb,mul_le_mul_of_nonneg_left hg hb]

theorem price_growth (B c : ℝ) (hB : 1 ≤ B) (hc : 0 ≤ c)
    (j : ℕ) (hj : 2 ≤ j) (h0 : c ≤ cost B j) (n : ℕ) :
    ((3:ℝ)^(n+1)-1)*(cost B j-c) ≤ 2*(cost B (j+n)-c) ∧
      cost B j ≤ cost B (j+n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    constructor
    · norm_num
    · exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc, pow_succ _ (n+1)]
    have h := geom_growth B hB (j+n) (by omega)
    constructor
    · linarith [ih.1,ih.2]
    · linarith [ih.2]

theorem gross (B N : ℝ) (j n : ℕ) :
    tail B N j n ≤ (3:ℝ)^j*(3^n-1) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail,Finset.sum_range_succ,← tail,pow_succ]
    split
    · rw [pow_add]
      linarith
    · nlinarith [show 0 ≤ (3:ℝ)^j*3^n by positivity]

theorem sharp (B N c : ℝ) (hB : 1 ≤ B) (hc : 0 ≤ c)
    (j : ℕ) (hj : 2 ≤ j) (h0 : c ≤ cost B j) (n : ℕ) :
    (cost B j-c)*tail B N j n ≤ 2*(3:ℝ)^j*max (N-c) 0 := by
  induction n with
  | zero =>
    simp only [tail,Finset.range_zero,Finset.sum_empty,mul_zero]
    positivity
  | succ n ih =>
    by_cases h : cost B (j+n) ≤ N
    · have a := gross B N j (n+1)
      have b := (price_growth B c hB hc j hj h0 n).1
      calc
        _ ≤ (cost B j-c)*(3^j*(3^(n+1)-1)) :=
          mul_le_mul_of_nonneg_left a (by linarith)
        _ = 3^j*((3^(n+1)-1)*(cost B j-c)) := by ring
        _ ≤ 3^j*(2*max (N-c) 0) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [le_max_left (N-c) 0]
        _ = _ := by ring
    · simpa only [tail,Finset.sum_range_succ,if_neg h,add_zero] using ih

theorem attained (B c : ℝ) (j : ℕ) (h : c ≤ cost B j) :
    (cost B j-c)*tail B (cost B j) j 1 =
      2*(3:ℝ)^j*max (cost B j-c) 0 := by
  simp [tail,max_eq_left (sub_nonneg.mpr h), mul_comm]

theorem aggregate {ι : Type*} (s : Finset ι) (B c : ℝ) (hB : 1 ≤ B) (hc : 0 ≤ c)
    (j : ℕ) (hj : 2 ≤ j) (h0 : c ≤ cost B j) (n : ℕ) (N : ι → ℝ) :
    (cost B j-c)*(∑ i ∈ s, tail B (N i) j n) ≤
    2*(3:ℝ)^j*(∑ i ∈ s, max (N i-c) 0) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => sharp B (N i) c hB hc j hj h0 n)

theorem cost_floor (B : ℝ) (hB : 1 ≤ B) (j : ℕ) (hj : 2 ≤ j) :
    32*B*((3:ℝ)^j)^2 ≤ 27*cost B j := by
  have h : (9:ℝ) ≤ 3^j := by
    rw [show (9:ℝ) = 3^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hj
  have e : 16*((3:ℝ)^j)^2 ≤ 27*pairs j := by
    unfold pairs
    nlinarith
  unfold cost
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ B by linarith)]

/-- If the number K of exceptional classes is small we can use the
observed count z = N / R^3. Otherwise we charge the field to K. -/
theorem high_field (U T z K : ℝ) (hU : 9 ≤ U) (ht : U ≤ T) (hz : 0 ≤ z) (hk : 0 ≤ K)
    (h : 100000*K ≤ T-1 → (T-1)*(T-3) ≤ 4*z) :
    4*U*T ≤ 27*z+450000*U*K := by
  by_cases v : 100000*K ≤ T-1
  · have h₁ : 16*T^2 ≤ 27*((T-1)*(T-3)) := by nlinarith
    nlinarith [h v, show 0 ≤ U*K by apply mul_nonneg <;> linarith]
  · have h₁ : T ≤ 112500*K := by linarith
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ U by linarith)]

theorem high_total {ι : Type*} (s : Finset ι) (U : ℝ) (T z K : ι → ℝ) (hU : 9 ≤ U)
    (h : ∀ i ∈ s, U ≤ T i ∧ 0 ≤ z i ∧ 0 ≤ K i ∧
      (100000*K i ≤ T i-1 → (T i-1)*(T i-3) ≤ 4*z i)) :
    4*U*(∑ i ∈ s, T i) ≤ 27*(∑ i ∈ s, z i) + 450000*U*(∑ i ∈ s, K i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨a,b,c,d⟩ := h i hi
  exact high_field U (T i) (z i) (K i) hU a b c d

theorem price_step (B : ℝ) (j : ℕ) :
    cost B (j+1) - cost B j = 16*B*3^j*((3:ℝ)^j-1) := by
  unfold cost pairs
  rw [pow_succ]
  ring

/-- The score can be capped after the comparison for j-1.
This uses only the number of roots, with no distribution hypothesis. -/
theorem cap {ι : Type*} (s : Finset ι) (B : ℝ) (hB : 1 ≤ B)
    (j : ℕ) (hj : 2 ≤ j) (n : ℕ) (N : ι → ℝ) (hN : ∀ i ∈ s, 0 ≤ N i) :
    16*B*3^j*(∑ i ∈ s, tail B (N i) j n) ≤ 27*∑ i ∈ s, N i := by
  have f := cost_floor B hB j hj
  have hc : 0 ≤ cost B j := by linarith [show 0 ≤ 32*B*((3:ℝ)^j)^2 by
                                                have : 0 ≤ B := by linarith
                                                positivity]
  have x := aggregate s B 0 hB (by norm_num) j hj hc n N
  simp only [sub_zero] at x
  rw [show (∑ i ∈ s, max (N i) 0) = ∑ i ∈ s, N i from
      Finset.sum_congr rfl (fun i hi => max_eq_left (hN i hi))] at x
  have hT : 0 ≤ ∑ i ∈ s, tail B (N i) j n := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    split <;> positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*(3:ℝ)^j by positivity)
  linarith [mul_le_mul_of_nonneg_right f hT]

end Syxtek.RankTail
