import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic
import PrimitiveFloorTrace

/-!
# First-third intervals for quadratic characters

The finite identities used for the two possible conductor residues modulo
three. They apply to integer-valued functions with the listed symmetries.
-/

namespace CohenLenstraWork.FirstThirdSymmetry

open scoped BigOperators

private theorem last_block (f : ℕ → ℤ) (q k : ℕ) (sign : ℤ) (hk : k < q)
    (reflect : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = sign * f n) :
    ∑ i ∈ Finset.range k, f (q - k + i) =
      sign * ∑ i ∈ Finset.range k, f (i + 1) := by
  calc
    _ = ∑ i ∈ Finset.range k, sign * f ((k - 1 - i) + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show q - k + i = q - ((k - 1 - i) + 1) by omega]
      exact reflect _ (by omega) (by omega)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect (fun i ↦ f (i + 1)) k]

private theorem three_blocks (f : ℕ → ℤ) (q k m : ℕ) (hq : q = k + 1 + m + k) :
    ∑ i ∈ Finset.range q, f i =
      (∑ i ∈ Finset.range (k + 1), f i) +
      (∑ i ∈ Finset.range m, f (k + 1 + i)) +
      ∑ i ∈ Finset.range k, f (q - k + i) := by
  conv_lhs => rw [hq, Finset.sum_range_add, Finset.sum_range_add]
  rw [show q - k = k + 1 + m by omega]

private theorem middle_block (f : ℕ → ℤ) (q k m : ℕ) (sign : ℤ) (hq : q = k + 1 + m + k)
    (f0 : f 0 = 0) (mean : ∑ i ∈ Finset.range q, f i = 0)
    (reflect : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = sign * f n) :
    ∑ i ∈ Finset.range m, f (k + 1 + i) =
      -(1 + sign) * ∑ i ∈ Finset.range k, f (i + 1) := by
  rw [three_blocks f q k m hq, Finset.sum_range_succ', f0, add_zero,
    last_block f q k sign (by omega) reflect] at mean
  linarith

/-- For `q = 3k+1`, the even character interval wraps around zero. -/
theorem even_wrapped_third (f : ℕ → ℤ) (q k : ℕ) (hq : q = 3 * k + 1)
    (period : ∀ n, f (n + q) = f n) (f0 : f 0 = 0)
    (even : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = f n) :
    ∑ i ∈ Finset.range (2*k+1), f (2*k+1+i) =
      2 * ∑ i ∈ Finset.range k, f (i + 1) := by
  have tail := last_block f q k 1 (by omega) (by simpa using even)
  have endpoint : 2 * k + 1 = q - k := by omega
  simp only [one_mul, ← endpoint] at tail
  calc
    _ = (∑ i ∈ Finset.range k, f (2*k+1+i)) + ∑ i ∈ Finset.range (k+1), f i := by
      have split := Finset.sum_range_add (fun i ↦ f (2*k+1+i)) k (k+1)
      rw [show k + (k+1) = 2*k+1 by omega] at split
      rw [split]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show 2*k+1 + (k+i) = i + q by omega, period]
    _ = _ := by rw [tail, Finset.sum_range_succ', f0, add_zero]; ring

/-- For `q = 3k+2`, the middle interval is complementary to two first thirds. -/
theorem even_middle_third (f : ℕ → ℤ) (q k : ℕ) (hq : q = 3 * k + 2)
    (f0 : f 0 = 0) (mean : ∑ i ∈ Finset.range q, f i = 0)
    (even : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = f n) :
    ∑ i ∈ Finset.range (k+1), f (k+1+i) =
      -2 * ∑ i ∈ Finset.range k, f (i + 1) := by
  simpa using middle_block f q k (k+1) 1 (by omega) f0 mean (by simpa using even)

/-- At a conductor prime to three, the third floor sum of an odd character
equals twice its sum on the first third. -/
theorem odd_floor_first_third (f : ℕ → ℤ) (q k : ℕ)
    (hq : q = 3*k+1 ∨ q = 3*k+2) (f0 : f 0 = 0)
    (mean : ∑ i ∈ Finset.range q, f i = 0)
    (odd : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = -f n) :
    -(∑ i ∈ Finset.range q, ((3*i/q : ℕ) : ℤ) * f i) =
      2 * ∑ i ∈ Finset.range k, f (i + 1) := by
  let m := q - 2*k - 1
  have length : q = k+1+m+k := by dsimp [m]; omega
  have first : ∑ i ∈ Finset.range (k+1), ((3*i/q : ℕ) : ℤ) * f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [Nat.div_eq_of_lt (show 3*i < q by omega)]
  have middle : (∑ i ∈ Finset.range m, ((3*(k+1+i)/q : ℕ) : ℤ) * f (k+1+i)) =
      ∑ i ∈ Finset.range m, f (k+1+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hdiv : 3*(k+1+i)/q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hdiv]
  have last : (∑ i ∈ Finset.range k, ((3*(q-k+i)/q : ℕ) : ℤ) * f (q-k+i)) =
      2 * ∑ i ∈ Finset.range k, f (q-k+i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hdiv : 3*(q-k+i)/q = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hdiv]
  have hodd : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = -1 * f n := by simpa using odd
  have midzero := middle_block f q k m (-1) length f0 mean hodd
  simp only [add_neg_cancel, neg_zero, zero_mul] at midzero
  rw [three_blocks (fun i ↦ ((3*i/q : ℕ) : ℤ) * f i) q k m length, first, middle, last,
    midzero, last_block f q k (-1) (by omega) hodd]
  ring

private theorem sum_by_threes (g : ℕ → ℤ) (q : ℕ) :
    ∑ n ∈ Finset.range (3*q), g n =
      ∑ m ∈ Finset.range q, (g (3*m) + g (3*m+1) + g (3*m+2)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

/-- The quadratic character with its factor at three removed can be evaluated
on the two shifted rows using the inverse of three modulo its conductor. -/
theorem character_at_two_offsets {q : ℕ} (χ : DirichletCharacter ℤ q) (b m : ℕ)
    (inverse : 3 * (b : ZMod q) = 1) :
    χ (3*(m : ZMod q)+1) = χ 3 * χ ((m : ZMod q)+b) ∧
    χ (3*(m : ZMod q)+2) = χ 3 * χ ((m : ZMod q)+2*b) := by
  constructor
  · rw [← map_mul, mul_add, inverse]
  · rw [← map_mul, mul_add, show (3 : ZMod q) * (2*b) = 2*(3*b) by ring, inverse]
    simp

/-- Splitting the ramified sum into the three residue classes gives the
difference of two first moments of the character with conductor away from three. -/
theorem ramified_floor_to_shifts (q b : ℕ) (u : ℤ) (g f : ℕ → ℤ)
    (row0 : ∀ m, g (3*m) = 0)
    (row1 : ∀ m, g (3*m+1) = u * f (m+b))
    (row2 : ∀ m, g (3*m+2) = -u * f (m+2*b)) :
    -(∑ n ∈ Finset.range (3*q), ((n/3 : ℕ) : ℤ) * g n) =
      u * ((∑ m ∈ Finset.range q, (m : ℤ) * f (m+2*b)) -
        ∑ m ∈ Finset.range q, (m : ℤ) * f (m+b)) := by
  rw [sum_by_threes, mul_sub, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [row0, row1, row2, show (3*m+1)/3 = m by omega, show (3*m+2)/3 = m by omega]
  ring

/-- Once the classical class number first moment supplies the ramified floor
identity, the remaining finite calculation gives twice the first-third sum. -/
theorem ramified_first_third (q k b : ℕ) (u h : ℤ) (g f : ℕ → ℤ)
    (cases : (q = 3*k+1 ∧ b = 2*k+1 ∧ u = 1) ∨
      (q = 3*k+2 ∧ b = k+1 ∧ u = -1))
    (period : ∀ n, f (n + q) = f n) (f0 : f 0 = 0)
    (mean : ∑ i ∈ Finset.range q, f i = 0)
    (even : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = f n)
    (row0 : ∀ m, g (3*m) = 0)
    (row1 : ∀ m, g (3*m+1) = u * f (m+b))
    (row2 : ∀ m, g (3*m+2) = -u * f (m+2*b))
    (firstMoment : -(∑ n ∈ Finset.range (3*q), ((n/3 : ℕ) : ℤ) * g n) = (q : ℤ)*h) :
    h = 2 * ∑ i ∈ Finset.range k, f (i+1) := by
  have shifted := CohenLenstraWork.PrimitiveFloorTrace.weighted_shift_interval q f period mean b b
  rw [show b+b = 2*b by omega] at shifted
  rw [ramified_floor_to_shifts q b u g f row0 row1 row2, shifted] at firstMoment
  have qpos : (0 : ℤ) < q := by
    exact_mod_cast (show 0 < q by rcases cases with hc | hc <;> omega)
  rcases cases with ⟨hq, rfl, rfl⟩ | ⟨hq, rfl, rfl⟩
  · rw [even_wrapped_third f q k hq period f0 even] at firstMoment
    apply mul_left_cancel₀ qpos.ne'
    linarith
  · rw [even_middle_third f q k hq f0 mean even] at firstMoment
    apply mul_left_cancel₀ qpos.ne'
    linarith

/-- The corresponding class number first moment at an unramified conductor. -/
theorem unramified_first_third (f : ℕ → ℤ) (q k : ℕ) (w v h : ℤ)
    (hq : q = 3*k+1 ∨ q = 3*k+2) (f0 : f 0 = 0)
    (mean : ∑ i ∈ Finset.range q, f i = 0)
    (odd : ∀ n, 1 ≤ n → n ≤ k → f (q - n) = -f n)
    (firstMoment : w * (-(∑ i ∈ Finset.range q, ((3*i/q : ℕ) : ℤ) * f i)) =
      2 * ((3 - v) * h)) :
    (3 - v) * h = w * ∑ i ∈ Finset.range k, f (i+1) := by
  rw [odd_floor_first_third f q k hq f0 mean odd] at firstMoment
  linarith

/-- The three possible ratios preserve every odd prime-power divisibility test. -/
theorem odd_prime_power_transfer (p j h Q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ratio : h = Q ∨ h = 2*Q ∨ Q = 2*h) : p^j ∣ h ↔ p^j ∣ Q := by
  have coprime : (p^j).Coprime 2 :=
    Nat.Coprime.pow_left j ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  rcases ratio with rfl | rfl | rfl
  · rfl
  · exact coprime.dvd_mul_left
  · exact coprime.dvd_mul_left.symm

end CohenLenstraWork.FirstThirdSymmetry
