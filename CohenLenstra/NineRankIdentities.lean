import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Two norm identities and a test for independent classes of order nine

The arithmetic construction uses the two norms to obtain ninth powers
of ideals. Four classes then suffice to certify an embedded pair of
cyclic groups of order nine.
-/

namespace Syxtek.CohenLenstra

theorem nine_norm_identities (a b : ℤ) :
    (a^9+8*b^9)^2 - (a^9-b^9)*(a^9-64*b^9) = 81*(a*b)^9 ∧
    (a^9-8*b^9)^2 - (a^9-b^9)*(a^9-64*b^9) = 49*(a*b)^9 := by
  constructor <;> ring

theorem nine_norm_size_bound (a b : ℕ) (hb : 2 ≤ b)
    (hlo : 4*b ≤ 3*a) (hhi : 2*a ≤ 3*b) :
    3969*a^6 < (a^9-b^9)*(64*b^9-a^9) := by
  have low := Nat.pow_le_pow_left hlo 9
  have high := Nat.pow_le_pow_left hhi 9
  have sixth := Nat.pow_le_pow_left hhi 6
  simp only [mul_pow] at low high sixth
  norm_num at low high sixth
  have hl : 10*b^9 ≤ a^9-b^9 := by omega
  have hh : 25*b^9 ≤ 64*b^9-a^9 := by omega
  have hs : a^6 ≤ 12*b^6 := by omega
  have h₁₂ : 4096 ≤ b^12 := (show 4096 ≤ 2^12 by decide).trans (Nat.pow_le_pow_left hb 12)
  have step : 3969*12 < 250*b^12 := by omega
  calc
    3969*a^6 ≤ 3969*(12*b^6) := Nat.mul_le_mul_left _ hs
    _ = (3969*12)*b^6 := by ring
    _ < (250*b^12)*b^6 := Nat.mul_lt_mul_of_pos_right step (by positivity)
    _ = (10*b^9)*(25*b^9) := by ring
    _ ≤ _ := Nat.mul_le_mul hl hh

private theorem four_nine_directions : ∀ x : ZMod 9 × ZMod 9, x ≠ 0 →
    ∃ n : Fin 9, n.val • x = (3,0) ∨ n.val • x = (0,3) ∨
      n.val • x = (3,3) ∨ n.val • x = (3,-3) := by
  decide

theorem injective_nine_pair_of_four_tests {A : Type*} [AddCommGroup A]
    (f : (ZMod 9 × ZMod 9) →+ A) (h₁ : f (3,0) ≠ 0) (h₂ : f (0,3) ≠ 0)
    (h₃ : f (3,3) ≠ 0) (h₄ : f (3,-3) ≠ 0) : Function.Injective f := by
  intro x y h
  by_contra hn
  obtain ⟨n,hn⟩ := four_nine_directions (x-y) (sub_ne_zero.mpr hn)
  have hz : f (n.val • (x-y)) = 0 := by rw [map_nsmul, map_sub, h, sub_self, nsmul_zero]
  rcases hn with h | h | h | h
  · exact h₁ (h ▸ hz)
  · exact h₂ (h ▸ hz)
  · exact h₃ (h ▸ hz)
  · exact h₄ (h ▸ hz)

end Syxtek.CohenLenstra
