module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.ParityTails

variable {I R : Type*} [Fintype I] [CommRing R]

def kernel (n s t : R) := (n-1)*s*t+1

theorem factor (n : R) (s x y : I → R) :
    (∑ i, ∑ j, kernel n (s i) (s j) * (x i*y j)) =
    (n-1)*(∑ i, s i*x i)*(∑ j, s j*y j)+(∑ i, x i)*(∑ j, y j) := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold kernel
    ring

theorem diagonal (n s : R) (hs : s*s = 1) : kernel n s s = n := by
  unfold kernel
  rw [mul_assoc, hs]
  ring

theorem remove_diagonal [DecidableEq I] (A : I → I → R) (c : R) (h : ∀ i, A i i = c) :
    -(∑ i, ∑ j ∈ Finset.univ.erase i, A i j) =
    (Fintype.card I : R)*c - ∑ i, ∑ j, A i j := by
  have e : (∑ i, ∑ j ∈ Finset.univ.erase i, A i j) + ∑ _ : I, c = ∑ i, ∑ j, A i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i) ▸
      Finset.sum_erase_add Finset.univ (A i) (Finset.mem_univ i)
  rw [← e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem balanced [DecidableEq I] (s : I → R) (hs : ∀ i, s i*s i = 1)
    (hz : ∑ i, s i = 0) :
    -(∑ i, ∑ j ∈ Finset.univ.erase i, kernel (Fintype.card I : R) (s i) (s j)) = 0 := by
  rw [remove_diagonal (fun i j => kernel (Fintype.card I : R) (s i) (s j)) (Fintype.card I : R) (fun i => diagonal _ _ (hs i))]
  have h := factor (Fintype.card I : R) s (fun _ => 1) (fun _ => 1)
  simp only [mul_one, hz, mul_zero, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  rw [h, sub_self]

theorem multiplier [DecidableEq I] (s x y : I → R) (hs : ∀ i, s i*s i = 1)
    (hxy : ∀ i, x i*y i = 1) :
    let n : R := Fintype.card I;
    -(∑ i, ∑ j ∈ Finset.univ.erase i, kernel n (s i) (s j)*(x i*y j)) =
      n^2 - ((n-1)*(∑ i, s i*x i)*(∑ j, s j*y j)+(∑ i, x i)*(∑ j, y j)) := by
  dsimp only
  rw [remove_diagonal (fun i j => kernel (Fintype.card I : R) (s i) (s j)*(x i*y j))
    (Fintype.card I : R) (fun i => by
    rw [hxy, mul_one, diagonal _ _ (hs i)]), factor, sq]

theorem odd_gap (n h : R) :
    -(n-h)*kernel n 1 (-1) = (n-h)*(n-2) := by unfold kernel; ring

theorem even_gap (n h : R) :
    -(n-h)*kernel n 1 1 = -(n-h)*n := by unfold kernel; ring

theorem tail_error (d x h w t : ℤ) (ht : 0 ≤ t) (e : d = x - h + w) :
    let y := (if t < max d (-d) then d else 0) + h
    max y (-y) ≤ 2*max w (-w) + (if t < 2*max x (-x) then max x (-x) else 0)
      + (if h = 0 then 0 else 2*t) := by
  dsimp only
  split_ifs <;> omega

theorem common_center (p z m n a b : ℤ)
    (h : let u := n*(2*m*z-p*a)-m*(2*n*z-p*b); -p < u ∧ u < p) :
    m*b = n*a := by
  have e : n*(2*m*z-p*a)-m*(2*n*z-p*b) = p*(m*b-n*a) := by ring
  dsimp only at h
  rw [e] at h
  have hp : 0 ≤ p := by omega
  by_cases H : m*b > n*a
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m*b-n*a by omega) hp
    rw [mul_one] at this
    omega
  by_cases L : m*b < n*a
  · have := Int.mul_le_mul_of_nonneg_left (show m*b-n*a ≤ -1 by omega) hp
    rw [mul_neg_one] at this
    omega
  omega

end Syxtek.CohenLenstra.ParityTails

#print axioms Syxtek.CohenLenstra.ParityTails.factor
#print axioms Syxtek.CohenLenstra.ParityTails.diagonal
#print axioms Syxtek.CohenLenstra.ParityTails.remove_diagonal
#print axioms Syxtek.CohenLenstra.ParityTails.balanced
#print axioms Syxtek.CohenLenstra.ParityTails.multiplier
#print axioms Syxtek.CohenLenstra.ParityTails.odd_gap
#print axioms Syxtek.CohenLenstra.ParityTails.even_gap
#print axioms Syxtek.CohenLenstra.ParityTails.tail_error
#print axioms Syxtek.CohenLenstra.ParityTails.common_center
