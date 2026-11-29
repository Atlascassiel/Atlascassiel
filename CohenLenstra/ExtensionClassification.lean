import CohenLenstra.ExtensionPresentation
import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# Classifying extensions from lifted generators

Fix a presentation of G with generator group L and relation map s. If
the generators lift to an abelian extension of G by E, the values of
the lifted relations give a model for that extension. When all maps
from L to E kill s, these values are independent of the chosen lift.
-/

namespace Syxtek.CohenLenstra.ExtensionPresentation

variable {L G E H : Type*} [AddCommGroup L] [AddCommGroup G] [AddCommGroup E] [AddCommGroup H]

def sequence (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : Function.Injective s) (h : s.range = f.ker) (c : L →+ E) :
    AddGroupExtension E (Middle s c) G where
  inl := includeKernel s c
  rightHom := projection f s h.le c
  inl_injective := includeKernel_injective s hs c
  range_inl_eq_ker_rightHom := (ker_projection f s h c).symm
  rightHom_surjective := projection_surjective f hf s h.le c

private lemma factor_into_kernel (T : AddGroupExtension E H G) (b : L →+ H)
    (hb : ∀ x, T.rightHom (b x) = 0) : ∃ d : L →+ E, ∀ x, b x = T.inl (d x) := by
  let e := AddEquiv.ofBijective T.inl.rangeRestrict
    ⟨fun _ _ he => T.inl_injective (congrArg Subtype.val he), T.inl.rangeRestrict_surjective⟩
  let br := b.codRestrict T.inl.range (fun x => T.range_inl_eq_ker_rightHom.ge (hb x))
  refine ⟨e.symm.toAddMonoidHom.comp br, fun x => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (br x))).symm

/-- A lift always gives a relation map, because each lifted relation
projects to zero in G. -/
theorem exists_relation_map (T : AddGroupExtension E H G) (f : L →+ G) (s : L →+ L)
    (h : s.range ≤ f.ker) (F : L →+ H) (covers : ∀ x, T.rightHom (F x) = f x) :
    ∃ c : L →+ E, ∀ z, F (s z) = T.inl (c z) := by
  apply factor_into_kernel T (F.comp s)
  intro x
  rw [AddMonoidHom.comp_apply,covers]
  exact h ⟨x,rfl⟩

/-- A lift whose relations have values c identifies the given extension
with the quotient constructed from c. The isomorphism fixes both ends. -/
noncomputable def equivOfLift (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : Function.Injective s) (h : s.range = f.ker) (c : L →+ E)
    (T : AddGroupExtension E H G) (F : L →+ H)
    (covers : ∀ x, T.rightHom (F x) = f x) (rel : ∀ z, F (s z) = T.inl (c z)) :
    (sequence f hf s hs h c).Equiv T := by
  let b := F.coprod T.inl
  have hb : (s.prod (-c)).range ≤ b.ker := by
    rintro _ ⟨z,rfl⟩
    change F (s z) + T.inl (-(c z)) = 0
    rw [rel,map_neg,add_neg_cancel]
  let g := QuotientAddGroup.lift _ b hb
  apply AddGroupExtension.Equiv.ofAddMonoidHom g
  · ext a
    change F 0 + T.inl a = T.inl a
    rw [map_zero,zero_add]
  · apply AddMonoidHom.ext
    intro a
    obtain ⟨⟨l,e⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (s.prod (-c)).range a
    change T.rightHom (F l + T.inl e) = f l
    rw [map_add,covers,T.rightHom_inl,add_zero]

theorem relation_map_unique (T : AddGroupExtension E H G) (f : L →+ G) (s : L →+ L)
    (kill : ∀ d : L →+ E, d.comp s = 0) (F₁ F₂ : L →+ H)
    (cover₁ : ∀ x, T.rightHom (F₁ x) = f x) (cover₂ : ∀ x, T.rightHom (F₂ x) = f x)
    (c₁ c₂ : L →+ E) (rel₁ : ∀ z, F₁ (s z) = T.inl (c₁ z))
    (rel₂ : ∀ z, F₂ (s z) = T.inl (c₂ z)) : c₁ = c₂ := by
  obtain ⟨d,hd⟩ := factor_into_kernel T (F₁-F₂) (fun x => by
    change T.rightHom (F₁ x - F₂ x) = 0
    rw [map_sub,cover₁,cover₂,sub_self])
  ext z
  apply T.inl_injective
  apply sub_eq_zero.mp
  rw [← rel₁,← rel₂]
  change (F₁-F₂) (s z) = 0
  rw [hd, show d (s z) = 0 from DFunLike.congr_fun (kill d) z, map_zero]

/-- Distinct relation maps give inequivalent extensions with fixed endpoints. -/
theorem relation_eq_of_equiv (f : L →+ G) (hf : Function.Surjective f) (s : L →+ L)
    (hs : Function.Injective s) (h : s.range = f.ker)
    (kill : ∀ d : L →+ E, d.comp s = 0) (c₁ c₂ : L →+ E)
    (e : (sequence f hf s hs h c₁).Equiv (sequence f hf s hs h c₂)) : c₁ = c₂ := by
  apply relation_map_unique (sequence f hf s hs h c₂) f s kill
    (e.toAddEquiv.toAddMonoidHom.comp (liftGenerators s c₁)) (liftGenerators s c₂)
  · intro x
    exact e.rightHom_map (liftGenerators s c₁ x)
  · intro x
    rfl
  · intro z
    change e (liftGenerators s c₁ (s z)) = includeKernel s c₂ (c₁ z)
    rw [lift_relation]
    exact e.map_inl (c₁ z)
  · exact lift_relation s c₂

end Syxtek.CohenLenstra.ExtensionPresentation
