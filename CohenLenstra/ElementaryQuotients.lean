import CohenLenstra.CyclicQuotients
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic

/-!
# Extending an ordinary quotient by a cyclic factor of prime order

A lift of a surjection f to a product B × C is surjective precisely when
its second coordinate is nontrivial on ker f, if C has prime order.
The excluded coordinates are exactly the characters factoring through B.
-/

namespace Syxtek.CohenLenstra

open scoped Classical BigOperators

private abbrev Onto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

local instance elementaryFiniteHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- Pullback along a surjection identifies maps on its target with maps
on its source that kill the kernel. -/
noncomputable def homEquivKillingKernel {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (hf : Function.Surjective f) :
    (B →* C) ≃ {g : A →* C // f.ker ≤ g.ker} where
  toFun h := ⟨h.comp f, fun x hx => by
    change h (f x) = 1
    rw [show f x = 1 from hx, map_one]⟩
  invFun g := (QuotientGroup.lift f.ker g.val g.property).comp
    (QuotientGroup.liftEquiv f.ker hf rfl).symm.toMonoidHom
  left_inv h := by
    ext b
    obtain ⟨x, rfl⟩ := hf b
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    have hn : f.ker ≤ (h.comp f).ker := fun y hy => by
      change h (f y) = 1
      rw [show f y = 1 from hy, map_one]
    change QuotientGroup.lift f.ker (h.comp f) hn (e.symm (f x)) = h (f x)
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl
  right_inv g := by
    apply Subtype.ext
    ext x
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    change QuotientGroup.lift f.ker g.val g.property (e.symm (f x)) = g.val x
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl

theorem prod_surjective_iff {A B C : Type*} [Group A] [Group B] [Group C] [Finite C]
    (hp : (Nat.card C).Prime) (f : A →* B) (g : A →* C) :
    Function.Surjective (f.prod g) ↔ Function.Surjective f ∧ ¬ f.ker ≤ g.ker := by
  let : Fact (Nat.card C).Prime := ⟨hp⟩
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨a, ha⟩ := h (b, 1)
      exact ⟨a, congrArg Prod.fst ha⟩
    · intro hk
      obtain ⟨c, hc⟩ := exists_ne (1 : C)
      obtain ⟨a, ha⟩ := h (1, c)
      exact hc ((congrArg Prod.snd ha).symm.trans (hk (congrArg Prod.fst ha)))
  · rintro ⟨hf, hk⟩ ⟨b,c⟩
    let r := g.comp f.ker.subtype
    have hr : Function.Surjective r := by
      rcases r.range.eq_bot_or_eq_top_of_prime_card with h | h
      · exfalso
        apply hk
        intro x hx
        exact congrArg (fun v : f.ker →* C => v ⟨x,hx⟩) (MonoidHom.range_eq_bot_iff.mp h)
      · exact MonoidHom.range_eq_top.mp h
    obtain ⟨x,hx⟩ := hf b
    obtain ⟨z,hz⟩ := hr ((g x)⁻¹*c)
    change g z = (g x)⁻¹*c at hz
    refine ⟨x*z, Prod.ext ?_ ?_⟩
    · change f (x*z) = b
      rw [map_mul, show f z = 1 from z.property, mul_one, hx]
    · change g (x*z) = c
      rw [map_mul, hz, mul_inv_cancel_left]

/-- All source groups in this finite counting identity may be nonabelian. -/
theorem card_surjections_prod_prime (A B C : Type*) [Group A] [Group B] [Group C]
    [Finite A] [Finite B] [Finite C] (hp : (Nat.card C).Prime) :
    Nat.card (Onto A (B × C)) =
      Nat.card (Onto A B) * (Nat.card (A →* C) - Nat.card (B →* C)) := by
  classical
  let E := Onto A B
  let Good (f : E) := {g : A →* C // ¬ f.val.ker ≤ g.ker}
  let eqv : Onto A (B × C) ≃ Σ f : E, Good f :=
    { toFun := fun h => by
        let f := (MonoidHom.fst B C).comp h.val
        let g := (MonoidHom.snd B C).comp h.val
        have hsurj : Function.Surjective (f.prod g) := by
          simpa [f, g] using h.property
        have a := (prod_surjective_iff hp f g).mp hsurj
        exact ⟨⟨f, a.1⟩, ⟨g, a.2⟩⟩
      invFun := fun ⟨f,g⟩ => ⟨f.val.prod g.val,
        (prod_surjective_iff hp f.val g.val).mpr ⟨f.property,g.property⟩⟩
      left_inv := fun h => Subtype.ext (MonoidHom.prod_unique h.val)
      right_inv := fun ⟨f,g⟩ => by
        obtain ⟨f,hf⟩ := f
        obtain ⟨g,hg⟩ := g
        rfl }
  let := Fintype.ofFinite E
  let := Fintype.ofFinite (A →* C)
  have fiber (f : E) : Nat.card (Good f) = Nat.card (A →* C) - Nat.card (B →* C) := by
    have bad := Nat.card_congr (homEquivKillingKernel (C := C) f.val f.property)
    change Nat.card {g : A →* C // ¬ f.val.ker ≤ g.ker} = _
    rw [bad]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Nat.card_congr eqv, Nat.card_sigma]
  simp_rw [fiber]
  change _ = Nat.card E * _
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

lemma card_surjections_prod_prime_real (A B C : Type*) [Group A] [Group B] [Group C]
    [Finite A] [Finite B] [Finite C] (hp : (Nat.card C).Prime) :
    (Nat.card (Onto A (B × C)) : ℝ) = (Nat.card (Onto A B) : ℝ) *
      ((Nat.card (A →* C) : ℝ) - Nat.card (B →* C)) := by
  rw [card_surjections_prod_prime A B C hp, Nat.cast_mul]
  by_cases h : Nonempty (Onto A B)
  · obtain ⟨f⟩ := h
    let e := homEquivKillingKernel (C := C) f.val f.property
    have hle : Nat.card (B →* C) ≤ Nat.card (A →* C) :=
      Nat.card_le_card_of_injective (fun v => (e v).val) (Subtype.val_injective.comp e.injective)
    rw [Nat.cast_sub hle]
  · let : IsEmpty (Onto A B) := ⟨fun f => h ⟨f⟩⟩
    simp

theorem card_homs_prime_target (p : ℕ) [Fact p.Prime] (B C : Type*) [CommGroup B] [Finite B]
    [CommGroup C] [Finite C] (hC : Nat.card C = p) :
    Nat.card (B →* C) = Nat.card (powMonoidHom p : B →* B).ker := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e := mulEquivOfPrimeCardEq hC (Complex.card_rootsOfUnity p)
  rw [Nat.card_congr e.monoidHomCongrRightEquiv, card_characters_in_roots]

/-- This identifies each factor used in the kernel sieve with an ordinary
surjection count on that kernel. It also covers k above the p-rank. -/
theorem card_surjections_elementary (p : ℕ) [Fact p.Prime] (A C : Type*) [CommGroup A] [Finite A]
    [CommGroup C] [Finite C] (hC : Nat.card C = p) (k : ℕ) :
    (Nat.card (Onto A (Fin k → C)) : ℝ) =
      ∏ j ∈ Finset.range k, ((Nat.card (powMonoidHom p : A →* A).ker : ℝ) - (p : ℝ)^j) := by
  classical
  have coordinates (k : ℕ) : Nat.card ((Fin k → C) →* C) = p^k := by
    have topker : (powMonoidHom p : (Fin k → C) →* (Fin k → C)).ker = ⊤ := by
      apply top_unique
      intro x _
      change x^p = 1
      funext j
      change (x j)^p = 1
      rw [← hC]
      exact pow_card_eq_one'
    rw [card_homs_prime_target p (Fin k → C) C hC, topker, Subgroup.card_top, Nat.card_fun,
      hC, Nat.card_fin]
  induction k with
  | zero =>
    let : Subsingleton (Onto A (Fin 0 → C)) :=
      ⟨fun f g => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
    let : Unique (Onto A (Fin 0 → C)) :=
      uniqueOfSubsingleton ⟨1, fun x => ⟨1, Subsingleton.elim _ _⟩⟩
    simp
  | succ k ih =>
    let e : (Fin (k+1) → C) ≃* (Fin k → C) × C :=
      { toEquiv := (Fin.consEquiv (fun _ : Fin (k+1) => C)).symm.trans (Equiv.prodComm _ _)
        map_mul' := fun _ _ => rfl }
    have hcard : Nat.card (Onto A (Fin (k+1) → C)) = Nat.card (Onto A ((Fin k → C) × C)) := by
      apply Nat.card_congr (Equiv.subtypeEquiv e.monoidHomCongrRightEquiv (fun f => ?_))
      constructor
      · intro hf
        exact e.surjective.comp hf
      · intro hf b
        obtain ⟨x,hx⟩ := hf (e b)
        exact ⟨x,e.injective hx⟩
    rw [hcard, card_surjections_prod_prime_real A (Fin k → C) C (hC ▸ (Fact.out : p.Prime)),
      ih, card_homs_prime_target p A C hC, coordinates k, Nat.cast_pow, Finset.prod_range_succ]

end Syxtek.CohenLenstra
