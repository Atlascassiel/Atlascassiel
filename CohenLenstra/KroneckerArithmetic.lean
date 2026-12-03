import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# The quadratic character used in the registered excess

On positive arguments `symbol` is exactly the function in R1.H1.R2.H1.
At zero we use the usual character extension for a nontrivial conductor.
-/

namespace CohenLenstraWork.KroneckerArithmetic

open ZMod

def atTwo (D : ℤ) : ℤ :=
  if D % 2 = 0 then 0 else if D % 8 = 1 then 1 else -1

def symbol (D : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    (atTwo D) ^ (n.factorization 2) * jacobiSym D (n / 2^(n.factorization 2))

private theorem odd_at_two (s : ℕ) (hs : s % 4 = 3) :
    atTwo (-(s : ℤ)) = jacobiSym 2 s := by
  have hos : Odd s := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hos, χ₈_nat_eq_if_mod_eight, atTwo]
  split_ifs <;> omega

private theorem reciprocal_negative (s t : ℕ) (hs : s % 4 = 3) (ht : Odd t) :
    jacobiSym (-(s : ℤ)) t = jacobiSym (t : ℤ) s := by
  have hos : Odd s := by exact Nat.odd_iff.mpr (by omega)
  have hot := Nat.odd_iff.mp ht
  rw [jacobiSym.neg _ ht]
  rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h | h
  · rw [χ₄_nat_one_mod_four h, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' hos h]
  · rw [χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hs h]
    ring

/-- At an odd negative fundamental discriminant the whole registered function,
including its even arguments, is one Jacobi symbol in the numerator. -/
theorem odd_conductor (s n : ℕ) (hs : s % 4 = 3) :
    symbol (-(s : ℤ)) n = jacobiSym (n : ℤ) s := by
  by_cases hn : n = 0
  · subst n
    simp [symbol, jacobiSym.zero_left (show 1 < s by omega)]
  let b := n.factorization 2
  let t := n / 2^b
  have reconstruct : 2^b * t = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hnd : ¬ 2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hn
  have ht : Odd t := Nat.odd_iff.mpr (by omega)
  rw [symbol, if_neg hn]
  change (atTwo (-(s : ℤ))) ^ b * jacobiSym (-(s : ℤ)) t = jacobiSym (n : ℤ) s
  rw [odd_at_two s hs, reciprocal_negative s t hs ht, ← jacobiSym.pow_left,
    ← jacobiSym.mul_left]
  congr 1
  exact_mod_cast reconstruct

private theorem even_discriminant (D : ℤ) (hD : D % 2 = 0) (n : ℕ) :
    symbol D n = if n % 2 = 0 then 0 else jacobiSym D n := by
  by_cases hn : n = 0
  · subst n
    simp [symbol]
  rw [symbol, if_neg hn, atTwo, if_pos hD]
  by_cases h : 2 ∣ n
  · have pos := Nat.prime_two.factorization_pos_of_dvd hn h
    simp [show n % 2 = 0 by omega, zero_pow (Nat.ne_of_gt pos)]
  · simp [Nat.factorization_eq_zero_of_not_dvd h, show n % 2 ≠ 0 by omega]

/-- The conductor has exactly two powers of two. -/
theorem four_conductor (s n : ℕ) (hs : s % 4 = 1) :
    symbol (-4 * (s : ℤ)) n = χ₄ (n : ZMod 4) * jacobiSym (n : ℤ) s := by
  rw [even_discriminant _ (by omega)]
  split_ifs with hn
  · rw [χ₄_nat_eq_if_mod_four, if_pos hn, zero_mul]
  · have hot : Odd n := Nat.odd_iff.mpr (by omega)
    rw [show -4 * (s : ℤ) = 4 * (-(s : ℤ)) by ring, jacobiSym.mul_left,
      jacobiSym.at_four hot, one_mul, jacobiSym.neg _ hot,
      jacobiSym.quadratic_reciprocity_one_mod_four hs hot]

/-- For `s = 1 mod 4`, the 2-part of the conductor contributes the character of −8. -/
theorem eight_conductor_one (s n : ℕ) (hs : s % 4 = 1) :
    symbol (-8 * (s : ℤ)) n = χ₈' (n : ZMod 8) * jacobiSym (n : ℤ) s := by
  rw [even_discriminant _ (by omega)]
  split_ifs with hn
  · rw [χ₈'_nat_eq_if_mod_eight, if_pos hn, zero_mul]
  · have hot : Odd n := Nat.odd_iff.mpr (by omega)
    rw [show -8 * (s : ℤ) = 4 * ((-2) * (s : ℤ)) by ring, jacobiSym.mul_left,
      jacobiSym.at_four hot, one_mul, jacobiSym.mul_left, jacobiSym.at_neg_two hot,
      jacobiSym.quadratic_reciprocity_one_mod_four hs hot]

/-- For `s = 3 mod 4`, reciprocity changes the 2-part to the character of 8. -/
theorem eight_conductor_three (s n : ℕ) (hs : s % 4 = 3) :
    symbol (-8 * (s : ℤ)) n = χ₈ (n : ZMod 8) * jacobiSym (n : ℤ) s := by
  rw [even_discriminant _ (by omega)]
  split_ifs with hn
  · rw [χ₈_nat_eq_if_mod_eight, if_pos hn, zero_mul]
  · have hot : Odd n := Nat.odd_iff.mpr (by omega)
    rw [show -8 * (s : ℤ) = 4 * (2 * (-(s : ℤ))) by ring, jacobiSym.mul_left,
      jacobiSym.at_four hot, one_mul, jacobiSym.mul_left, jacobiSym.at_two hot,
      reciprocal_negative s n hs hot]

private theorem jacobi_shift (s n k : ℕ) :
    jacobiSym (↑(n + k*s) : ℤ) s = jacobiSym (n : ℤ) s := by
  apply jacobiSym.mod_left'
  push_cast
  simp

theorem odd_reflect (s n : ℕ) (hs : s % 4 = 3) (hn : n ≤ s) :
    symbol (-(s : ℤ)) (s-n) = -symbol (-(s : ℤ)) n := by
  rw [odd_conductor _ _ hs, odd_conductor _ _ hs]
  have hmod : jacobiSym (↑(s-n) : ℤ) s = jacobiSym (-(n : ℤ)) s := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_sub hn]
    simp [sub_eq_add_neg]
  rw [hmod, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), χ₄_nat_three_mod_four hs]
  ring

theorem odd_double (s n : ℕ) (hs : s % 4 = 3) :
    symbol (-(s : ℤ)) (2*n) = atTwo (-(s : ℤ)) * symbol (-(s : ℤ)) n := by
  rw [odd_conductor _ _ hs, odd_conductor _ _ hs, odd_at_two s hs, Nat.cast_mul,
    Nat.cast_ofNat, jacobiSym.mul_left]

theorem four_half_shift (s n : ℕ) (hs : s % 4 = 1) :
    symbol (-4*(s : ℤ)) (n+2*s) = -symbol (-4*(s : ℤ)) n := by
  have h : χ₄ (↑(n+2*s) : ZMod 4) = -χ₄ (n : ZMod 4) := by
    simp only [χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  rw [four_conductor _ _ hs, four_conductor _ _ hs, jacobi_shift, h]
  ring

theorem eight_half_shift (s n : ℕ) (hs : Odd s) :
    symbol (-8*(s : ℤ)) (n+4*s) = -symbol (-8*(s : ℤ)) n := by
  have hos := Nat.odd_iff.mp hs
  rcases (show s % 4 = 1 ∨ s % 4 = 3 by omega) with h | h
  · have hχ : χ₈' (↑(n+4*s) : ZMod 8) = -χ₈' (n : ZMod 8) := by
      simp only [χ₈'_nat_eq_if_mod_eight]
      split_ifs <;> omega
    rw [eight_conductor_one _ _ h, eight_conductor_one _ _ h, jacobi_shift, hχ]
    ring
  · have hχ : χ₈ (↑(n+4*s) : ZMod 8) = -χ₈ (n : ZMod 8) := by
      simp only [χ₈_nat_eq_if_mod_eight]
      split_ifs <;> omega
    rw [eight_conductor_three _ _ h, eight_conductor_three _ _ h, jacobi_shift, hχ]
    ring

end CohenLenstraWork.KroneckerArithmetic
