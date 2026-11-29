import CohenLenstra.PGroupPresentation
import CohenLenstra.ExtensionClassification
import CohenLenstra.ElementaryQuotients
import Mathlib.Algebra.Category.Grp.Basic

/-!
# A finite list of abelian extensions with elementary kernel

For finite abelian p-groups G and E with E killed by p, there is a
list of |Hom(G,E)| extensions. Every abelian extension with these
endpoints occurs exactly once up to an isomorphism fixing both ends.
The middle groups are finite abelian p-groups.
-/

namespace Syxtek.CohenLenstra

namespace ClassifiedExtensions

variable {G E H : Type*} [CommGroup G] [CommGroup E]

private def asAdd [CommGroup H] (T : GroupExtension E H G) :
    AddGroupExtension (Additive E) (Additive H) (Additive G) where
  inl := T.inl.toAdditive
  rightHom := T.rightHom.toAdditive
  inl_injective := T.inl_injective
  range_inl_eq_ker_rightHom := by ext x; exact SetLike.ext_iff.mp T.range_inl_eq_ker_rightHom x
  rightHom_surjective := T.rightHom_surjective

private def asMul [AddCommGroup H] (S : AddGroupExtension (Additive E) H (Additive G)) :
    GroupExtension E (Multiplicative H) G where
  inl := S.inl.toMultiplicative
  rightHom := S.rightHom.toMultiplicative
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by ext x; exact SetLike.ext_iff.mp S.range_inl_eq_ker_rightHom x
  rightHom_surjective := S.rightHom_surjective

private def toMulEquiv {J : Type*} [AddCommGroup H] [CommGroup J]
    {S : AddGroupExtension (Additive E) H (Additive G)} {T : GroupExtension E J G}
    (e : S.Equiv (asAdd T)) : (asMul S).Equiv T where
  __ := e.toAddEquiv.toMultiplicative
  inl_comm := e.inl_comm
  rightHom_comm := e.rightHom_comm

private def toAddEquiv {J : Type*} [AddCommGroup H] [CommGroup J]
    {S : AddGroupExtension (Additive E) H (Additive G)} {T : GroupExtension E J G}
    (e : (asMul S).Equiv T) : S.Equiv (asAdd T) where
  __ := e.toMulEquiv.toAdditive
  inl_comm := e.inl_comm
  rightHom_comm := e.rightHom_comm

private noncomputable def relationHomEquiv {L : Type*} [AddCommGroup L]
    (f : L →+ Additive G) (hf : Function.Surjective f) (s : L →+ L) (h : s.range = f.ker)
    (kill : ∀ d : L →+ Additive E, d.comp s = 0) : (G →* E) ≃ (L →+ Additive E) := by
  let F : Multiplicative L →* G := f.toMultiplicative
  let e := homEquivKillingKernel (C := E) F hf
  apply e.trans
  exact
    { toFun := fun d => d.val.toAdditive
      invFun := fun d => ⟨d.toMultiplicative,fun x hx => by
        obtain ⟨z,hz⟩ := h.ge (show x.toAdd ∈ f.ker from hx)
        change d x.toAdd = 0
        rw [← hz]
        exact DFunLike.congr_fun (kill d) z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_middle [CommGroup H] (T : GroupExtension E H G) :
    Nat.card H = Nat.card E * Nat.card G := by
  let e := MulEquiv.ofBijective T.inl.rangeRestrict
    ⟨fun _ _ he => T.inl_injective (congrArg Subtype.val he),T.inl.rangeRestrict_surjective⟩
  have hc : Nat.card T.rightHom.ker = Nat.card E := by
    rw [← T.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr e.toEquiv).symm
  rw [← T.rightHom.ker.card_mul_index,hc,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr T.rightHom_surjective,Subgroup.card_top]

local instance [Finite G] [Finite E] : Finite (G →* E) :=
  Finite.of_injective (fun f : G →* E => (f : G → E)) DFunLike.coe_injective

theorem finite_family (p : ℕ) [Fact p.Prime] (G E : Type) [CommGroup G] [Finite G]
    [CommGroup E] [Finite E] (hg : IsPGroup p G) (hexp : ∀ x : E, x^p = 1) :
    ∃ (I : Type) (_ : Fintype I) (B : I → CommGrpCat.{0}) (S : ∀ i, GroupExtension E (B i) G),
      Nat.card I = Nat.card (G →* E) ∧ (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧
      ∀ (J : Type) [CommGroup J] (T : GroupExtension E J G),
        ∃! i : I, Nonempty ((S i).Equiv T) := by
  classical
  obtain ⟨ι,_,f,s,hf,hs,h,kills⟩ := IntegerPresentation.finite_p_group_presentation p G hg
  have he : ∀ x : Additive E, (p : ℤ) • x = 0 := by
    intro x
    rw [natCast_zsmul]
    exact hexp x.toMul
  let kill := kills (Additive E) he
  let I := (ι → ℤ) →+ Additive E
  let eqIndex := relationHomEquiv f hf s h kill
  let : Finite I := Finite.of_equiv (G →* E) eqIndex
  let : Fintype I := Fintype.ofFinite I
  let B (c : I) := CommGrpCat.of (Multiplicative (ExtensionPresentation.Middle s c))
  let seq (c : I) := ExtensionPresentation.sequence f hf s hs h c
  let S (c : I) : GroupExtension E (B c) G := asMul (seq c)
  refine ⟨I,inferInstance,B,S,(Nat.card_congr eqIndex).symm,?_,?_⟩
  · intro c
    have hc := card_middle (S c)
    have : Finite (B c) := Nat.finite_of_card_ne_zero (hc ▸ mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
    refine ⟨this,IsPGroup.iff_card.mpr ?_⟩
    have hE : IsPGroup p E := fun x => ⟨1,by simpa only [pow_one] using hexp x⟩
    obtain ⟨a,ha⟩ := hE.exists_card_eq
    obtain ⟨b,hb⟩ := hg.exists_card_eq
    exact ⟨a+b,by rw [hc,ha,hb,pow_add]⟩
  · intro J _ T
    let T' := asAdd T
    obtain ⟨F,hF⟩ := IntegerPresentation.lift_free_generators T'.rightHom T'.rightHom_surjective f
    obtain ⟨c,hc⟩ := ExtensionPresentation.exists_relation_map T' f s h.le F hF
    let e := ExtensionPresentation.equivOfLift f hf s hs h c T' F hF hc
    refine ⟨c,⟨toMulEquiv e⟩,?_⟩
    rintro c' ⟨e'⟩
    exact ExtensionPresentation.relation_eq_of_equiv f hf s hs h kill c' c
      ((toAddEquiv e').trans e.symm)

end ClassifiedExtensions
end Syxtek.CohenLenstra
