import Mathlib

namespace Syxtek.CohenLenstra.SexticCharacterDigits

theorem eisenstein_ramification (a b : ℤ) :
    (a - 2 * b)^2 - (a - 2 * b) * (2 * a - b) + (2 * a - b)^2 =
      3 * (a^2 - a * b + b^2) := by ring

theorem ramified_norm_residue :
    ∀ a b : ZMod 3, a^2 - a * b + b^2 = 0 ↔ a + b = 0 := by decide

theorem elementary_digit (s : ℕ) (h : 9 ∣ s) :
    (¬ 27 ∣ 2 * s) ↔ s % 27 = 9 ∨ s % 27 = 18 := by omega

theorem agreement_forces_zero (s predicted : ℕ) (h : 9 ∣ s)
    (he : s % 27 = predicted % 27) : predicted % 9 = 0 := by omega

theorem two_sign_identity (c s w : ℝ) (h : c^2 + s^2 = 1) :
    c^2 + ((2 * w - 1) * s)^2 = 1 - 4 * w * (1 - w) * s^2 := by
  linear_combination h

theorem surjective_value_count {V W : Type*} [AddGroup V] [AddGroup W]
    [Fintype V] [DecidableEq W] (f : V →+ W) (hf : Function.Surjective f) (t : Finset W) :
    (Finset.univ.filter fun v => f v ∈ t).card = t.card * Nat.card f.ker := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ t f]
  apply Finset.sum_const_nat
  intro w _
  exact (Fintype.card_subtype (fun v => f v = w)).symm.trans
    (Nat.card_eq_fintype_card.symm.trans
      (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf w)))

theorem counts_at_two_and_five {V : Type*} [AddGroup V] [Fintype V]
    (f : V →+ ZMod 3 × ZMod 3) (hf : Function.Surjective f) :
    (Finset.univ.filter fun v => (f v).1 ≠ 0).card = 6 * Nat.card f.ker ∧
    (Finset.univ.filter fun v => (f v).1 = 0 ∧ (f v).2 ≠ 0).card = 2 * Nat.card f.ker := by
  let t := (Finset.univ : Finset (ZMod 3 × ZMod 3)).filter fun z => z.1 ≠ 0
  let u := (Finset.univ : Finset (ZMod 3 × ZMod 3)).filter fun z => z.1 = 0 ∧ z.2 ≠ 0
  have ht : t.card = 6 := by decide
  have hu : u.card = 2 := by decide
  have h₁ := (surjective_value_count f hf t).trans (congrArg (· * Nat.card f.ker) ht)
  have h₂ := (surjective_value_count f hf u).trans (congrArg (· * Nat.card f.ker) hu)
  simpa only [t, u, Finset.mem_filter, Finset.mem_univ, true_and] using And.intro h₁ h₂

end Syxtek.CohenLenstra.SexticCharacterDigits
