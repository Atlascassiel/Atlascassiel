import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Counts of cyclic quotients from torsion

Finite abelian duality identifies characters of order dividing n with
n-torsion. For a target of prime order every nontrivial map is surjective.
-/

namespace Syxtek.CohenLenstra

open scoped Classical

private noncomputable def charactersInRoots (n : ℕ) (A : Type*) [CommGroup A] :
    (A →* rootsOfUnity n ℂ) ≃ {f : A →* ℂˣ // ∀ x, (f x)^n = 1} where
  toFun f := ⟨(rootsOfUnity n ℂ).subtype.comp f, fun x => (f x).property⟩
  invFun f := f.val.codRestrict (rootsOfUnity n ℂ) f.property
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

theorem card_characters_in_roots (n : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* rootsOfUnity n ℂ) = Nat.card (powMonoidHom n : A →* A).ker := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  let tr : {f : A →* ℂˣ // ∀ x, (f x)^n = 1} ≃
      (powMonoidHom n : A →* A).ker :=
    Equiv.subtypeEquiv e.toEquiv (fun x => by
      change (∀ a, (x a)^n = 1) ↔ (e x)^n = 1
      rw [← map_pow, e.map_eq_one_iff]
      exact ⟨fun h => MonoidHom.ext (fun a => by simpa using h a),
        fun h a => by simpa using congrArg (fun f : A →* ℂˣ => f a) h⟩)
  exact Nat.card_congr ((charactersInRoots n A).trans tr)

/-- This includes the numbers of surjections to a cyclic group of order
three that enter the degree-zero field moment. -/
theorem card_surjections_prime (p : ℕ) [Fact p.Prime] (A G : Type*)
    [CommGroup A] [Finite A] [CommGroup G] [Finite G] (hG : Nat.card G = p) :
    Nat.card {f : A →* G // Function.Surjective f} =
      Nat.card (powMonoidHom p : A →* A).ker - 1 := by
  classical
  have hp := (Fact.out : p.Prime)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (Nat.card G).Prime := ⟨hG ▸ hp⟩
  let : Nontrivial G := (Finite.one_lt_card_iff_nontrivial (α := G)).mp (hG ▸ hp.one_lt)
  let : Finite (A →* G) :=
    Finite.of_injective (fun f : A →* G => (f : A → G)) DFunLike.coe_injective
  let : Fintype (A →* G) := Fintype.ofFinite _
  have hs (f : A →* G) : Function.Surjective f ↔ f ≠ 1 := by
    constructor
    · intro h h1
      exact top_ne_bot ((MonoidHom.range_eq_top.mpr h).symm.trans (MonoidHom.range_eq_bot_iff.mpr h1))
    · intro h
      rcases f.range.eq_bot_or_eq_top_of_prime_card with hb | ht
      · exact (h (MonoidHom.range_eq_bot_iff.mp hb)).elim
      · exact MonoidHom.range_eq_top.mp ht
  have hcard : Nat.card {f : A →* G // Function.Surjective f} = Nat.card (A →* G) - 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hs)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let e := mulEquivOfPrimeCardEq hG (Complex.card_rootsOfUnity p)
  rw [hcard, Nat.card_congr e.monoidHomCongrRightEquiv, card_characters_in_roots]

end Syxtek.CohenLenstra
