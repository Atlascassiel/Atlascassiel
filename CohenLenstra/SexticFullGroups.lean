import Mathlib

namespace Syxtek.CohenLenstra.SexticFullGroups

theorem square_surjective_excludes_two {G : Type*} [Group G] [Finite G]
    (hsq : Function.Surjective (fun x : G => x^2)) : ¬ 2 ∣ Nat.card G := by
  exact fun hd => (exists_prime_orderOf_dvd_card' (G := G) 2 hd).elim fun g hg =>
    (fun hgOne : g = 1 => by simp [hgOne] at hg)
      ((Finite.injective_iff_surjective.mpr hsq)
        (show g^2 = (1 : G)^2 by simpa only [one_pow, ← hg] using pow_orderOf_eq_one g))

theorem whole_group_from_genera {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G)
    (spans : Function.Surjective (fun x : G ⧸ H => x^2))
    (bound : Nat.card G < 3 * Nat.card H) : H = ⊤ := by
  exact H.index_eq_one.mp (show H.index = 1 from
    (fun (hlt : H.index < 3) (hodd : ¬ 2 ∣ H.index) => by omega)
      (Nat.lt_of_mul_lt_mul_right (H.index_mul_card.trans_lt bound))
      (square_surjective_excludes_two spans))

theorem carry_identity (H R : ℤ) :
    (H + R) / 9 = H / 9 + (R + H % 9) / 9 := by omega

theorem reduced_norm_bound (a b c A : ℤ) (ha : 0 ≤ a) (hb : b*b ≤ a*a)
    (hc : a ≤ c) (hd : 4*a*c - b*b = A) : 3*a*a ≤ A := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hc)]

theorem dyadic_bucket_step (n b k : ℕ) (lo : n^b < 2^k) (hi : 2^k ≤ (n+1)^b) :
    (2*n)^b < 2^(k+b) ∧ 2^(k+b) ≤ (2*(n+1))^b := by
  simpa only [mul_pow, pow_add, Nat.mul_comm (2^k) (2^b)] using
    And.intro (Nat.mul_lt_mul_of_pos_left lo (pow_pos (show 0 < (2:ℕ) by decide) b))
      (Nat.mul_le_mul_left (2^b) hi)

end Syxtek.CohenLenstra.SexticFullGroups
