import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# The half-period sum and the signed first moment

These finite integer identities require reflection and doubling at odd
conductor, or a sign change after half a period at even conductor.
-/

namespace CohenLenstraWork.HalfPeriodMoment

open scoped BigOperators

def excess (q : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range (q/2), f (i+1)

def firstMoment (q : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range q, (i : ℤ) * f i

private theorem two_rows (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), g i =
      ∑ i ∈ Finset.range k, (g (2*i) + g (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private theorem reflected_pairs (g : ℕ → ℤ) (k : ℕ) (g0 : g 0 = 0) :
    ∑ i ∈ Finset.range (2*k+1), g i =
      ∑ i ∈ Finset.range k, (g (i+1) + g (2*k+1-(i+1))) := by
  have upper : (∑ i ∈ Finset.range k, g (k+1+i)) =
      ∑ i ∈ Finset.range k, g (2*k+1-(i+1)) := by
    rw [← Finset.sum_range_reflect (fun j ↦ g (k+1+j)) k]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    congr 1
    omega
  conv_lhs => rw [show 2*k+1 = (k+1)+k by omega, Finset.sum_range_add]
  rw [Finset.sum_range_succ', g0, add_zero, upper, Finset.sum_add_distrib]

private theorem even_reflected_pairs (g : ℕ → ℤ) (k : ℕ) (g0 : g 0 = 0) :
    ∑ i ∈ Finset.range (2*k+1), g i =
      ∑ i ∈ Finset.range k, (g (2*(i+1)) + g (2*k+1-2*(i+1))) := by
  rw [Finset.sum_range_succ', g0, add_zero, two_rows (fun i ↦ g (i+1)) k,
    Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (fun x y : ℤ ↦ x + y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    rw [show 2*i+1+1 = 2*(i+1) by omega]
  · rw [← Finset.sum_range_reflect (fun j ↦ g (2*j+1)) k]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    congr 1
    omega

theorem odd_half_moment (k : ℕ) (f : ℕ → ℤ) (a : ℤ) (unit : a*a = 1)
    (reflect : ∀ n, n ≤ 2*k+1 → f (2*k+1-n) = -f n)
    (double : ∀ n, f (2*n) = a*f n) :
    ((2*k+1 : ℕ) : ℤ) * excess (2*k+1) f = (a-2) * firstMoment (2*k+1) f := by
  let q := 2*k+1
  let L := ∑ i ∈ Finset.range k, f (i+1)
  let W := ∑ i ∈ Finset.range k, ((i+1 : ℕ) : ℤ) * f (i+1)
  let S := firstMoment q f
  let g (i : ℕ) := (i : ℤ)*f i
  have g0 : g 0 = 0 := by simp [g]
  have pair (n : ℕ) (hn : n ≤ q) :
      g n + g (q-n) = (2*(n : ℤ) - q)*f n := by
    have reflected : f (q-n) = -f n := reflect n hn
    simp only [g, Nat.cast_sub hn, reflected]
    ring
  have first : S = 2*W - (q : ℤ)*L := by
    change (∑ i ∈ Finset.range q, g i) = _
    rw [reflected_pairs g k g0]
    dsimp only [W, L]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [pair (i+1) (by dsimp [q]; omega)]
    ring
  have second : S = a*(4*W - (q : ℤ)*L) := by
    change (∑ i ∈ Finset.range q, g i) = _
    rw [even_reflected_pairs g k g0]
    dsimp only [W, L]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [pair (2*(i+1)) (by dsimp [q]; omega), double, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have multiplied : a*S = 4*W - (q : ℤ)*L := by
    rw [second, ← mul_assoc, unit, one_mul]
  have e : excess q f = L := by simp only [excess, q, show (2*k+1)/2 = k by omega, L]
  change (q : ℤ) * excess q f = (a-2)*S
  rw [e]
  linarith

theorem even_half_moment (k : ℕ) (f : ℕ → ℤ) (f0 : f 0 = 0)
    (shift : ∀ n, f (n+k) = -f n) :
    ((2*k : ℕ) : ℤ) * excess (2*k) f = (-2) * firstMoment (2*k) f := by
  have fk : f k = 0 := by simpa [f0] using shift 0
  have e : excess (2*k) f = ∑ i ∈ Finset.range k, f i := by
    have s := Finset.sum_range_succ' f k
    rw [Finset.sum_range_succ, fk, f0, add_zero, add_zero] at s
    simpa only [excess, show 2*k/2 = k by omega] using s.symm
  have s : firstMoment (2*k) f = -(k : ℤ) * ∑ i ∈ Finset.range k, f i := by
    rw [firstMoment, show 2*k = k+k by omega, Finset.sum_range_add,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm k i, shift, Nat.cast_add]
    ring
  rw [e, s, Nat.cast_mul, Nat.cast_ofNat]
  ring

end CohenLenstraWork.HalfPeriodMoment
