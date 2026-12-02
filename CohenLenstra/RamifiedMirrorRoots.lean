import Mathlib

namespace Syxtek.CohenLenstra.RamifiedMirrorRoots

theorem cubic_discriminant_factor (q n h : ℤ) :
    4 * (3*q*n)^3 - 27 * (q*h)^2 = 27*q^2*(4*q*n^3-h^2) := by
  ring

theorem ninth_power_criterion {G : Type*} [AddCommGroup G] (a : G) :
    (∃ x : G, (3 : ℕ) • x = a ∧ ∃ y : G, (3 : ℕ) • y = x) ↔
      ∃ y : G, (9 : ℕ) • y = a := by
  constructor
  · rintro ⟨x, hx, y, hy⟩
    rw [← hy] at hx
    exact ⟨y, by simpa only [← mul_smul, Nat.reduceMul] using hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨(3 : ℕ) • y, by simpa only [← mul_smul, Nat.reduceMul] using hy, y, rfl⟩

theorem filtered_fiber_card {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (a : H) (w : G) (hw : f w = a) :
    Nat.card {x : G // f x = a} = Nat.card {z : G // f z = 0} := by
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨x.val - w, by rw [map_sub, x.property, hw, sub_self]⟩
      invFun := fun z => ⟨z.val + w, by rw [map_add, z.property, zero_add, hw]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }

theorem ramified_class_is_cube {G : Type*} [AddCommGroup G] (r : G)
    (hr : 2 • r = 0) : 3 • r = r := by
  calc
    3 • r = 2 • r + r := by rw [show (3 : ℕ) = 2 + 1 by decide, add_smul, one_smul]
    _ = r := by rw [hr, zero_add]

theorem secondary_ratio_bounds {z : ℝ} (hz : 0 < z) :
    0 < 2*z^2/(1+z^2) ∧ 2*z^2/(1+z^2) < 2 := by
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 1+z^2)).2
    ring_nf
    linarith

theorem nonzero_reading_kernel {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (f : V →ₗ[ZMod 3] ZMod 3) (hf : f ≠ 0) :
    3 * Nat.card (LinearMap.ker f) = Nat.card V := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let e := (f v)⁻¹ • v
  have he : f e = 1 := by simp [e, hv]
  have recover (c : ZMod 3) (y : LinearMap.ker f) : f ((y : V) + c • e) = c := by
    have hy : f (y : V) = 0 := y.property
    simp [hy, he]
  let pairing : V ≃ ZMod 3 × LinearMap.ker f :=
    { toFun := fun x => ⟨f x, ⟨x - f x • e, by simp [LinearMap.mem_ker, he]⟩⟩
      invFun := fun p => (p.2 : V) + p.1 • e
      left_inv := fun x => sub_add_cancel _ _
      right_inv := by
        rintro ⟨c, y⟩
        apply Prod.ext
        · exact recover c y
        · apply Subtype.ext
          change (y : V) + c • e - f ((y : V) + c • e) • e = y
          rw [recover, add_sub_cancel_right] }
  have three : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa only [Nat.card_prod, three] using (Nat.card_congr pairing).symm

theorem tame_secondary_difference (u : ℚ) :
    ((1+u)^3 - (1+u^3))/3 = u*(1+u) := by ring

end Syxtek.CohenLenstra.RamifiedMirrorRoots
