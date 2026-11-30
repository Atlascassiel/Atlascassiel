import CohenLenstra.HalfOrderProfile
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Torsion from the finite pairing in the tame character derivative -/

namespace Syxtek.CohenLenstra

open scoped Classical BigOperators

noncomputable def tamePairSum (p : ℕ) (A : Type*) [CommGroup A] [Fintype A] (j : ℕ) : ℂ :=
  ∑ x : A, ∑ χ : AddChar (Additive A) ℂ, χ (Additive.ofMul (x^(p^j)))

theorem tame_pair_sum_eq (p : ℕ) (A : Type*) [CommGroup A] [Fintype A] (j : ℕ) :
    tamePairSum p A j = (Nat.card A : ℂ) * torsionProfile p A j := by
  classical
  unfold tamePairSum
  simp_rw [AddChar.sum_apply_eq_ite]
  change (∑ x : A, if x^(p^j) = 1 then (Fintype.card (Additive A) : ℂ) else 0) = _
  have hA : Fintype.card (Additive A) = Nat.card A := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  have hc : (Finset.univ.filter (fun x : A => x^(p^j) = 1)).card =
      torsionProfile p A j := by
    rw [← Fintype.card_subtype]
    change Fintype.card _ = Nat.card {x : A // x^(p^j) = 1}
    exact Nat.card_eq_fintype_card.symm
  simp [Finset.sum_ite, hA, hc, mul_comm]

/-- Once the order is known, pair sums up to half the order exponent identify
the whole group. The prime average replaces each finite pair sum divided by
the square of the group order. -/
theorem tame_pairings_recognize_type (p n : ℕ) [Fact p.Prime]
    (A B : Type*) [CommGroup A] [Fintype A] [CommGroup B] [Fintype B]
    (pa : IsPGroup p A) (pb : IsPGroup p B)
    (ca : Nat.card A = p^n) (cb : Nat.card B = p^n) :
    Nonempty (A ≃* B) ↔ ∀ j ≤ n/2, tamePairSum p A j = tamePairSum p B j := by
  rw [p_group_iso_iff_half_order_profile p n A B pa pb ca cb]
  have nz : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  constructor
  · intro h j hj
    rw [tame_pair_sum_eq, tame_pair_sum_eq, ca, cb, h j hj]
  · intro h j hj
    have eq := h j hj
    rw [tame_pair_sum_eq, tame_pair_sum_eq, ← ca.trans cb.symm] at eq
    exact_mod_cast mul_left_cancel₀ nz eq

end Syxtek.CohenLenstra
