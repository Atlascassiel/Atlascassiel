import Mathlib

/-! # Finite certificates for two ideal classes of high odd order -/

namespace Syxtek.CohenLenstra

theorem injective_of_prime_kernel_tests {G H : Type*} [Group G] [Finite G] [Group H]
    (f : G →* H) (tests : ∀ g : G, (orderOf g).Prime → f g ≠ 1) : Function.Injective f := by
  apply f.ker_eq_bot_iff.mp
  by_contra ne
  have gt := (Subgroup.one_lt_card_iff_ne_bot f.ker).mpr ne
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card f.ker ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) p dvd
  exact tests g.1 (by rwa [Subgroup.orderOf_coe, hg]) g.2

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem order_three_residue_certificates :
    (13 : ZMod 31)^2 = -17 ∧ (13 : ZMod 37)^2 = 21 ∧
    (((2+13 : ZMod 31)/(2-13 : ZMod 31))^10 = 25) ∧
    (((13-2 : ZMod 37)/(13+2 : ZMod 37))^12 = 10) ∧
    (25 : ZMod 31) ≠ 1 ∧ (10 : ZMod 37) ≠ 1 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide⟩
  · rw [div_pow]
    exact (div_eq_iff (pow_ne_zero _ (by decide : (2-13 : ZMod 31) ≠ 0))).2 (by decide)
  · rw [div_pow]
    exact (div_eq_iff (pow_ne_zero _ (by decide : (13+2 : ZMod 37) ≠ 0))).2 (by decide)

theorem norm_bound_for_pair {a b k : ℤ} (nonpos : a^2-(k+2)*a*b+b^2 ≤ 0) :
    |a^2-(k+2)*a*b+b^2| ≤ k*a*b := by
  rw [abs_of_nonpos nonpos]
  nlinarith [sq_nonneg (a-b)]

end Syxtek.CohenLenstra
