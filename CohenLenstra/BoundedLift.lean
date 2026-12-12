import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Discarding rare labels. E denotes omitted witnesses divided by R^3.
The counting and geometric estimates are inputs. -/
namespace Syxtek.BoundedLift

theorem exponent (e : ℕ) (he : 2 ≤ e) : e ≤ 3*(e/2) := by omega

theorem repeated_part {α : Type*} (s : Finset α) (p e : α → ℕ)
    (hp : ∀ i ∈ s, 1 ≤ p i) (he : ∀ i ∈ s, 2 ≤ e i) :
    (∏ i ∈ s, p i ^ e i) ≤ (∏ i ∈ s, p i ^ (e i/2))^3 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro i hi
  rw [← pow_mul, Nat.mul_comm (e i/2)]
  exact pow_le_pow_right₀ (hp i hi) (exponent _ (he i hi))

theorem lift_bound (s G R : ℕ) (hs : s ≤ R^5) (hG : G ≤ s^3) :
    G ≤ R^15 := by
  calc
    _ ≤ (R^5)^3 := hG.trans (Nat.pow_le_pow_left hs 3)
    _ = _ := by rw [← pow_mul]

theorem same_axis_forces_square (p Y m : ℕ) (hp : Nat.Prime p)
    (hY : p ∣ Y) (hY2 : ¬ p^2 ∣ Y) (hm : p^4 ∣ m*Y) :
    p^3 ∣ m := by
  obtain ⟨z, hz⟩ := hY
  have h1 : ¬ p ∣ z := by
    intro hh
    apply hY2
    rw [hz, pow_two]
    exact Nat.mul_dvd_mul_left p hh
  have h2 : p^4 ∣ m*(p*z) := hz ▸ hm
  rw [show (4:ℕ) = 3+1 by rfl, pow_succ, mul_comm (p^3), mul_left_comm] at h2
  have h3 : p^3 ∣ m*z := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
  exact (hp.coprime_iff_not_dvd.mpr h1).pow_left 3 |>.dvd_of_dvd_mul_right h3

theorem medium_prime_loss (D R : ℝ) (hr : 0 ≤ R)
    (h : 10000000*D ≤ R^2) :
    500 * (2*(6*D*16*(8*R) + 3*D*(8*R)*8)) ≤ R^3 := by
  linarith [mul_le_mul_of_nonneg_right h hr, pow_nonneg hr 3]

theorem budget (T K E : ℝ) (he : 0 ≤ E) (hk : 0 ≤ K)
    (h : 100000*(K+E/20000) ≤ T-1) :
    100000*K ≤ T-1 ∧ 5*E ≤ T-1 := by
  constructor <;> linarith

theorem mix (T b E z : ℝ) (ht : 9 ≤ T)
    (he : 5*E ≤ T-1) (hb : 25000*b ≤ (T-1)*(T-3))
    (lo : 3*((T-1)*(T-3)-b) ≤ 10*(z+E))
    (hi : 5*z ≤ 9*((T-1)*(T-3)-b)+5120*b) :
    (T-1)*(T-3) ≤ 4*z ∧ z ≤ 2*(T-1)*(T-3) := by
  have h := mul_nonneg (show 0 ≤ T-1 by linarith) (show 0 ≤ T-9 by linarith)
  constructor <;> linarith

theorem mixed_error (T K E b z W : ℝ) (ht : 9 ≤ T)
    (hk : 0 ≤ K) (he : 0 ≤ E)
    (bad : 100000*K ≤ T-1 → 25000*b ≤ (T-1)*(T-3))
    (lo : 3*((T-1)*(T-3)-b) ≤ 10*(z+E))
    (hi : 5*z ≤ 9*((T-1)*(T-3)-b)+5120*b)
    (coarse : 0 ≤ W ∧ W ≤ 27*T)
    (correct : (T-1)*(T-3) ≤ 4*z → z ≤ 2*(T-1)*(T-3) → W = T-3) :
    |W-(T-3)| ≤ 5400000*K + 270*E := by
  by_cases h : 100000*(K+E/20000) ≤ T-1
  · obtain ⟨hK,hE⟩ := budget T K E he hk h
    obtain ⟨hl,hu⟩ := mix T b E z ht hE (bad hK) lo hi
    rw [correct hl hu, sub_self, abs_zero]
    positivity
  push Not at h
  exact abs_le.mpr ⟨by linarith [coarse.1], by linarith [coarse.2]⟩

theorem total_error {α : Type*} (s : Finset α) (W A K E : α → ℝ)
    (h : ∀ i ∈ s, |W i-A i| ≤ 5400000*K i + 270*E i) :
    (∑ i ∈ s, |W i-A i|) ≤ 5400000*(∑ i ∈ s, K i)+270*(∑ i ∈ s, E i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

theorem normalize (R X C E : ℝ) (hr : 0 < R) (h : E ≤ C*X*R^2) :
    R*(E/R^3) ≤ C*X := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h hr.le]

theorem residue_cut (R X C N E : ℝ) (hr : 0 < R)
    (hn : N ≤ C*X*R^6) (he : R^11*E ≤ 3*R^4*N) :
    R*E ≤ 3*C*X := by
  apply le_of_mul_le_mul_left _ (show 0 < R^10 by positivity)
  linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ R^4 by positivity)]

end Syxtek.BoundedLift
