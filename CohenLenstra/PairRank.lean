import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! A factor of two in the count still determines the rank.
The arithmetic input is a two-sided bound on the normalized count. -/

namespace Syxtek.PairRank

def pairs (j : ℕ) : ℝ := ((3:ℝ)^j-1)*(3^j-2)

theorem nonneg (j : ℕ) : 0 ≤ pairs j := by
  cases j with
  | zero => norm_num [pairs]
  | succ i =>
    unfold pairs
    rw [pow_succ]
    have h : (1:ℝ) ≤ 3^i := one_le_pow₀ (by norm_num)
    exact mul_nonneg (by linarith) (by linarith)

theorem gap (j : ℕ) : 9 * pairs j < pairs (j+1) := by
  unfold pairs
  rw [pow_succ]
  have h : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
  linarith

theorem increasing : StrictMono pairs := by
  apply strictMono_nat_of_lt_succ
  intro j
  linarith [gap j, nonneg j]

/-- y is the pair count divided by B^3. The observed quantity z may
underestimate or overestimate that count by a factor of two. -/
theorem threshold (r j : ℕ) (y z : ℝ)
    (lo : 17 * pairs r ≤ 50 * y) (hi : 25 * y ≤ 19 * pairs r)
    (low : y ≤ 2 * z) (high : z ≤ 2 * y) :
    38 * pairs j < 25 * z ↔ j < r := by
  constructor
  · intro h
    by_contra! hj
    linarith [increasing.monotone hj]
  · intro hj
    have hr := increasing.monotone (show j + 1 ≤ r from hj)
    linarith [gap j, nonneg j]

theorem unique_rank {r s : ℕ} {x y z : ℝ}
    (hr : 17 * pairs r ≤ 50 * x ∧ 25 * x ≤ 19 * pairs r ∧ x ≤ 2*z ∧ z ≤ 2*x)
    (hs : 17 * pairs s ≤ 50 * y ∧ 25 * y ≤ 19 * pairs s ∧ y ≤ 2*z ∧ z ≤ 2*y) :
    r = s := by
  have eq : ∀ j, j < r ↔ j < s := fun j =>
    (threshold r j x z hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).symm.trans
      (threshold s j y z hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)
  exact le_antisymm (not_lt.mp (fun h => lt_irrefl s ((eq s).mp h)))
    (not_lt.mp (fun h => lt_irrefl r ((eq r).mpr h)))

noncomputable def score (z : ℝ) (j : ℕ) : ℝ := by
  classical
  exact if 38 * pairs j < 25 * z then 2 * (3:ℝ)^j else 0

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

theorem rank_excess (r J : ℕ) (hJ : r ≤ J) (y z : ℝ)
    (lo : 17 * pairs r ≤ 50*y) (hi : 25*y ≤ 19 * pairs r)
    (low : y ≤ 2*z) (high : z ≤ 2*y) :
    (∑ j ∈ Finset.range J, if 0 < j then score z j else 0) =
      max (3^r - 3 : ℝ) 0 := by
  classical
  rw [← sum_positive r]
  symm
  calc
    _ = ∑ j ∈ Finset.range r, if 0 < j then score z j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := (threshold r j y z lo hi low high).mpr (Finset.mem_range.mp hj)
      simp [score,h]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hJ)
      intro j _ hn
      have h : ¬ 38 * pairs j < 25*z :=
        (threshold r j y z lo hi low high).not.mpr (by simpa using hn)
      simp [score,h]

theorem surplus_identity (r : ℕ) :
    (3:ℝ)^r + 2 * (if r = 0 then (1:ℝ) else 0) = 3 + max (3^r - 3 : ℝ) 0 := by
  cases r with
  | zero => norm_num
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k), pow_succ]
    have h : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
    rw [max_eq_left (by linarith)]
    ring

theorem split_obstruction (u k1 k2 k3 k12 : ℤ) :
    (u*(k12+k1+k2+k3)-3*k1*k2)+2*(k1+k2+k3)+2 =
      u*k12+(u+2)*(k1+k2+k3)-3*k1*k2+2 := by ring

/-- Squared lengths for the first vector in a reduced basis of rank three. -/
theorem reduced_bound (a b c q : ℝ) (h₁ : a ≤ 2*b) (h₂ : b ≤ 2*c)
    (h : a ≤ q ∨ b ≤ q ∨ c ≤ q) (hq : 0 ≤ q) : a ≤ 4*q := by
  rcases h with h|h|h <;> linarith

/-- Here m is the absolute determinant parameter, y the largest norm and
l the maximum length of the reduced vector. Normalize the other bounds by B. -/
theorem reduced_separation (m y l B : ℝ) (hy : 0 ≤ y) (hl : 0 ≤ l)
    (hm : 45*B^7 < m) (hb : 0 ≤ B) (h₁ : y^2 ≤ 2*B^6) (h₂ : l^2 ≤ 108*B^8) :
    3*y*l < m := by
  have e : (3*y*l)^2 ≤ (45*B^7)^2 := by
    calc
      _ = 9*(y^2*l^2) := by ring
      _ ≤ 9*((2*B^6)*(108*B^8)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
      _ ≤ (45*B^7)^2 := by
        nlinarith [show 0 ≤ B^14 by positivity]
  have p : 0 ≤ 45*B^7 := by positivity
  have t : 0 ≤ 3*y*l := by positivity
  nlinarith

end Syxtek.PairRank
