import CohenLenstra.HalfOrderProfile

/-! # Recovering a finite abelian 3-group from the orders after a one-prime change -/

namespace Syxtek.CohenLenstra

noncomputable def cubicKernelTail (A : Type*) [CommGroup A] : ℕ → ℕ
  | 0 => torsionProfile 3 A 0
  | j+1 => torsionProfile 3 A (j+1) + 2 * torsionProfile 3 A j

/-- The probability that the changed group's order is divisible by 3^k when
the original group has order 3^t. The arithmetic prime law is a separate input. -/
noncomputable def cubicOrderSurvival (A : Type*) [CommGroup A] (t k : ℕ) : ℚ :=
  if k ≤ t+1 then (cubicKernelTail A (t+1-k) : ℚ) / (3 * (Nat.card A : ℚ)) else 0

theorem cubic_order_top_positive (A : Type*) [CommGroup A] [Finite A] (t : ℕ) :
    0 < cubicOrderSurvival A t (t+1) := by
  simp only [cubicOrderSurvival, le_refl, if_true, Nat.sub_self, cubicKernelTail]
  have numerator : 0 < torsionProfile 3 A 0 := by
    unfold torsionProfile
    exact Nat.card_pos
  have denominator : 0 < Nat.card A := Nat.card_pos
  positivity

private theorem exponent_le_of_readings (A B : Type*) [CommGroup A] [Finite A] [CommGroup B]
    (t u : ℕ) (eq : ∀ k, cubicOrderSurvival A t k = cubicOrderSurvival B u k) : t ≤ u := by
  by_contra! h
  have top := cubic_order_top_positive A t
  rw [eq] at top
  simp [cubicOrderSurvival, show ¬t+1 ≤ u+1 by omega] at top

theorem cubic_order_readings_identify (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (t u : ℕ) (pa : IsPGroup 3 A) (pb : IsPGroup 3 B)
    (ca : Nat.card A = 3^t) (cb : Nat.card B = 3^u) :
    Nonempty (A ≃* B) ↔ ∀ k, cubicOrderSurvival A t k = cubicOrderSurvival B u k := by
  constructor
  · rintro ⟨e⟩
    have card := Nat.card_congr e.toEquiv
    have exp : t = u := pow_right_injective₀ (by decide : 0 < (3:ℕ)) (by decide)
      (ca.symm.trans (card.trans cb))
    subst u
    have tail (j : ℕ) : cubicKernelTail A j = cubicKernelTail B j := by
      cases j <;> simp only [cubicKernelTail, torsion_profile_congr e]
    intro k
    simp only [cubicOrderSurvival, tail, card]
  · intro eq
    have exp := Nat.le_antisymm (exponent_le_of_readings A B t u eq)
      (exponent_le_of_readings B A u t (fun k => (eq k).symm))
    subst u
    have tail (j : ℕ) (hj : j ≤ t/2) : cubicKernelTail A j = cubicKernelTail B j := by
      have h := eq (t+1-j)
      have sub : t+1-(t+1-j) = j := by omega
      simp only [cubicOrderSurvival, Nat.sub_le, if_true, sub, ca, cb] at h
      have den : (3 * ((3^t : ℕ) : ℚ)) ≠ 0 := by positivity
      have h' := congrArg (fun x : ℚ => x * (3 * ((3^t : ℕ) : ℚ))) h
      simp only [div_mul_cancel₀ _ den] at h'
      exact_mod_cast h'
    apply (p_group_iso_iff_half_order_profile 3 t A B pa pb ca cb).2
    intro j hj
    induction j with
    | zero => exact tail 0 hj
    | succ j ih =>
      have h := tail (j+1) hj
      simp only [cubicKernelTail, ih (by omega)] at h
      omega

end Syxtek.CohenLenstra
