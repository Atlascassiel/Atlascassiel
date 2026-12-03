import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card

namespace Syxtek.CohenLenstra.GaussianPrimeOrder

theorem selected_reading (u v : ZMod 3) (h : u ≠ 0 ∨ v ≠ 0) :
    (if u ≠ v then u + 2*v else u + v) ≠ 0 := by
  by_cases huv : u = v
  · subst v
    rw [if_neg (fun hn => hn rfl), ← two_mul]
    exact mul_ne_zero (by decide) (h.elim id id)
  · rw [if_pos huv, show (2 : ZMod 3) = -1 by decide, neg_one_mul, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr huv

theorem independent_cyclic_maps {A B G : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup G] (s : A →+ G) (t : B →+ G) (f : G →+ A)
    (hs : Function.LeftInverse f s) (ht : ∀ b, f (t b) = 0)
    (hi : Function.Injective t) :
    Function.Injective (fun z : A × B => s z.1 + t z.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  change s a + t b = s c + t d at h
  have hac := congrArg f h
  simp only [map_add, hs a, hs c, ht, add_zero] at hac
  subst c
  exact Prod.ext rfl (hi (add_left_cancel h))

theorem two_mark_index {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]
    (i : (ZMod 3 × ZMod n) →+ G) (hi : Function.Injective i) :
    Nat.card G = Nat.card (G ⧸ i.range) * (3*n) := by
  have hc := Nat.card_congr (AddMonoidHom.ofInjective hi).toEquiv
  rw [i.range.card_eq_card_quotient_mul_card_addSubgroup, ← hc, Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

end Syxtek.CohenLenstra.GaussianPrimeOrder
