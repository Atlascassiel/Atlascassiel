import CohenLenstra.ArtinCorrelation
import CohenLenstra.ElementaryQuotients
import CohenLenstra.CyclicPowers

/-!
# Counting surjections after appending a cyclic prime-power factor

When all prime characters of the previous target lift to the new
exponent, the count factors. This applies when appending cyclic
factors in decreasing order of their exponents.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

private abbrev Onto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

local instance cyclicFactorFiniteHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

theorem prod_onto_iff_restriction {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) :
    Function.Surjective (f.prod g) ↔ Function.Surjective f ∧
      Function.Surjective (g.comp f.ker.subtype) := by
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨a,ha⟩ := h (b,1)
      exact ⟨a,congrArg Prod.fst ha⟩
    · intro c
      obtain ⟨a,ha⟩ := h (1,c)
      exact ⟨⟨a,congrArg Prod.fst ha⟩,congrArg Prod.snd ha⟩
  · rintro ⟨hf,hg⟩ ⟨b,c⟩
    obtain ⟨a,ha⟩ := hf b
    obtain ⟨d,hd⟩ := hg ((g a)⁻¹*c)
    change g d = (g a)⁻¹*c at hd
    refine ⟨a*d, Prod.ext ?_ ?_⟩
    · change f (a*d) = b
      rw [map_mul, show f d = 1 from d.property,mul_one,ha]
    · change g (a*d) = c
      rw [map_mul,hd,mul_inv_cancel_left]

theorem prod_cyclic_power_onto_iff {A B : Type*} [Group A] [Group B] (p j : ℕ) [Fact p.Prime]
    (f : A →* B) (g : A →* rootsOfUnity ((p^j)*p) ℂ) :
    Function.Surjective (f.prod g) ↔ Function.Surjective f ∧
      ¬ f.ker ≤ ((rootPower (p^j) p).comp g).ker := by
  rw [prod_onto_iff_restriction]
  apply and_congr_right
  intro _
  classical
  apply not_iff_not.mp
  rw [not_not]
  have h : ∀ u : f.ker →* rootsOfUnity ((p^j)*p) ℂ, ¬ Function.Surjective u ↔
      ∀ a, (u a : ℂˣ)^(p^j) = 1 := by
    rw [← pow_succ]
    exact fun u => not_surjective_to_cyclic_power_iff p j u
  apply (h _).trans
  exact ⟨fun hu a ha => Subtype.ext (hu ⟨a,ha⟩),
    fun hu a => congrArg (fun z : rootsOfUnity p ℂ => z.val) (hu a.property)⟩

private theorem card_excluded_coordinates {A B : Type*} [CommGroup A] [Finite A]
    [CommGroup B] [Finite B] (p j : ℕ) [Fact p.Prime]
    (base : ∀ χ : B →* rootsOfUnity p ℂ, ∀ b : B, b^(p^j) = 1 → χ b = 1)
    (f : A →* B) (hf : Function.Surjective f) :
    Nat.card {g : A →* rootsOfUnity ((p^j)*p) ℂ //
      f.ker ≤ ((rootPower (p^j) p).comp g).ker} =
      Nat.card (B →* rootsOfUnity p ℂ) * Nat.card (powMonoidHom (p^j) : A →* A).ker := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let P := rootsOfUnity p ℂ
  let C := rootsOfUnity ((p^j)*p) ℂ
  let red (g : A →* C) := (rootPower (p^j) p).comp g
  let K := {χ : A →* P // f.ker ≤ χ.ker}
  let Bad := {g : A →* C // f.ker ≤ (red g).ker}
  let q (g : Bad) : K := ⟨red g.val,g.property⟩
  let e := homEquivKillingKernel (C := P) f hf
  let := Fintype.ofFinite K
  have fibers (χ : K) : Nat.card {g : Bad // q g = χ} =
      Nat.card (powMonoidHom (p^j) : A →* A).ker := by
    let eqv : {g : Bad // q g = χ} ≃ {g : A →* C // red g = χ.val} :=
      { toFun := fun g => ⟨g.val.val,congrArg Subtype.val g.property⟩
        invFun := fun g => ⟨⟨g.val, by rw [g.property]; exact χ.property⟩,
          Subtype.ext g.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eqv]
    apply card_character_lifts A (p^j) p χ.val
    intro a ha
    have he : (e.symm χ).comp f = χ.val := congrArg Subtype.val (e.apply_symm_apply χ)
    rw [← he]
    apply base (e.symm χ) (f a)
    rw [← map_pow, ha, map_one]
  change Nat.card Bad = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_sigma]
  simp_rw [fibers]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  simp [P]

theorem card_surjections_append_cyclic (A B : Type*) [CommGroup A] [Finite A]
    [CommGroup B] [Finite B] (p j : ℕ) [Fact p.Prime]
    (base : ∀ χ : B →* rootsOfUnity p ℂ, ∀ b : B, b^(p^j) = 1 → χ b = 1) :
    Nat.card (Onto A (B × rootsOfUnity ((p^j)*p) ℂ)) =
      Nat.card (Onto A B) * (Nat.card (powMonoidHom ((p^j)*p) : A →* A).ker -
        Nat.card (B →* rootsOfUnity p ℂ) * Nat.card (powMonoidHom (p^j) : A →* A).ker) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C := rootsOfUnity ((p^j)*p) ℂ
  let E := Onto A B
  let Good (f : E) := {g : A →* C // ¬ f.val.ker ≤ ((rootPower (p^j) p).comp g).ker}
  let eqv : Onto A (B × C) ≃ Σ f : E, Good f :=
    { toFun := fun h => by
        let f := (MonoidHom.fst B C).comp h.val
        let g := (MonoidHom.snd B C).comp h.val
        have hs : Function.Surjective (f.prod g) := by simpa [f,g] using h.property
        have hg := (prod_cyclic_power_onto_iff p j f g).mp hs
        exact ⟨⟨f,hg.1⟩,⟨g,hg.2⟩⟩
      invFun := fun ⟨f,g⟩ => ⟨f.val.prod g.val,(prod_cyclic_power_onto_iff p j _ _).mpr
        ⟨f.property,g.property⟩⟩
      left_inv := fun h => Subtype.ext (MonoidHom.prod_unique h.val)
      right_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl }
  let := Fintype.ofFinite E
  let := Fintype.ofFinite (A →* C)
  have fiber (f : E) : Nat.card (Good f) =
      Nat.card (powMonoidHom ((p^j)*p) : A →* A).ker -
        Nat.card (B →* rootsOfUnity p ℂ) * Nat.card (powMonoidHom (p^j) : A →* A).ker := by
    rw [← card_excluded_coordinates p j base f.val f.property, ← card_characters_in_roots]
    change Nat.card {g : A →* C // ¬ f.val.ker ≤ ((rootPower (p^j) p).comp g).ker} =
      Nat.card (A →* C) - Nat.card {g : A →* C // f.val.ker ≤ ((rootPower (p^j) p).comp g).ker}
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl _
  rw [Nat.card_congr eqv,Nat.card_sigma]
  simp_rw [fiber]
  change _ = Nat.card E * _
  simp [Nat.card_eq_fintype_card,Nat.mul_comm]

end Syxtek.CohenLenstra
