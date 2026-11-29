import CohenLenstra.ExtensionMarks
import CohenLenstra.ExtensionRealization
import Mathlib.GroupTheory.GroupExtension.Basic

/-!
# Which extension represents a marked pair

Every marked pair is realized by a quotient of its original source.
Two such realizations give equivalent extensions exactly when their
kernel and quotient identifications agree under the induced map.
-/

namespace Syxtek.CohenLenstra.ExtensionMarks

variable {A G E H J : Type*} [CommGroup A] [CommGroup G] [CommGroup E] [CommGroup H] [CommGroup J]

private def kernelMap (T : GroupExtension E H G) : E →* T.rightHom.ker :=
  T.inl.codRestrict _ (fun x => T.rightHom_inl x)

noncomputable def leftEndpoint (T : GroupExtension E H G) : T.rightHom.ker ≃* E :=
  (MulEquiv.ofBijective (kernelMap T) ⟨fun _ _ h => T.inl_injective (congrArg Subtype.val h), by
    intro x
    obtain ⟨e,he⟩ := T.range_inl_eq_ker_rightHom.ge x.property
    exact ⟨e,Subtype.ext he⟩⟩).symm

theorem inl_leftEndpoint (T : GroupExtension E H G) (x : T.rightHom.ker) :
    T.inl (leftEndpoint T x) = (x : H) :=
  congrArg Subtype.val ((leftEndpoint T).symm_apply_apply x)

noncomputable abbrev mark (T : GroupExtension E H G) (v : Onto A H) : Mark A G E :=
  ofSurjection T.rightHom T.rightHom_surjective (leftEndpoint T) v

theorem ker_from_mark (T : GroupExtension E H G) (v : Onto A H) :
    v.val.ker = (mark T v).2.val.ker.map (mark T v).1.val.ker.subtype :=
  ker_of_quotient_realizing_pair (mark T v).1.val (mark T v).2.val T.rightHom
    (leftEndpoint T) v.val (fun _ => rfl) (fun _ => rfl)

theorem same_mark_of_equiv (T : GroupExtension E H G) (U : GroupExtension E J G)
    (e : T.Equiv U) (v : Onto A H) :
    mark U ⟨e.toMulEquiv.toMonoidHom.comp v.val,e.toMulEquiv.surjective.comp v.property⟩ =
      mark T v := by
  apply (eq_iff _ _).mpr
  refine ⟨fun a => e.rightHom_map (v.val a),?_⟩
  intro a hu ht
  apply U.inl_injective
  change U.inl (leftEndpoint U ⟨e (v.val a),hu⟩) = U.inl (leftEndpoint T ⟨v.val a,ht⟩)
  rw [inl_leftEndpoint,← e.map_inl,inl_leftEndpoint]

theorem equiv_of_same_mark (T : GroupExtension E H G) (U : GroupExtension E J G)
    (v : Onto A H) (w : Onto A J) (hm : mark T v = mark U w) : Nonempty (T.Equiv U) := by
  have hk : v.val.ker = w.val.ker := by rw [ker_from_mark T v,ker_from_mark U w,hm]
  let t := QuotientGroup.liftEquiv v.val.ker v.property rfl
  let u := QuotientGroup.liftEquiv v.val.ker w.property hk
  let g := t.symm.trans u
  have hg (a : A) : g (v.val a) = w.val a := by
    change u (t.symm (v.val a)) = w.val a
    rw [show t.symm (v.val a) = (a : A ⧸ v.val.ker) from t.symm_apply_apply (a : A ⧸ v.val.ker)]
    rfl
  obtain ⟨hh,he⟩ := (eq_iff _ _).mp hm
  refine ⟨GroupExtension.Equiv.ofMonoidHom g.toMonoidHom ?_ ?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨a,ha⟩ := v.property (T.inl x)
    have ht : T.rightHom (v.val a) = 1 := by rw [ha,T.rightHom_inl]
    have hu : U.rightHom (w.val a) = 1 := (hh a).symm.trans ht
    have hleft : leftEndpoint T ⟨v.val a,ht⟩ = x :=
      T.inl_injective ((inl_leftEndpoint T _).trans ha)
    have hright : leftEndpoint U ⟨w.val a,hu⟩ = x := (he a ht hu).symm.trans hleft
    change g (T.inl x) = U.inl x
    rw [← ha,hg,← hright,inl_leftEndpoint]
  · apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := v.property x
    change U.rightHom (g (v.val a)) = T.rightHom (v.val a)
    rw [hg]
    exact (hh a).symm

def ofKernelEquiv (q : H →* G) (hq : Function.Surjective q) (e : q.ker ≃* E) :
    GroupExtension E H G where
  inl := q.ker.subtype.comp e.symm.toMonoidHom
  rightHom := q
  inl_injective := Subtype.val_injective.comp e.symm.injective
  range_inl_eq_ker_rightHom := by
    ext h
    constructor
    · rintro ⟨x,rfl⟩
      exact (e.symm x).property
    · intro hh
      exact ⟨e ⟨h,hh⟩,congrArg Subtype.val (e.symm_apply_apply ⟨h,hh⟩)⟩
  rightHom_surjective := hq

theorem leftEndpoint_ofKernelEquiv (q : H →* G) (hq : Function.Surjective q)
    (e : q.ker ≃* E) (a : q.ker) : leftEndpoint (ofKernelEquiv q hq e) a = e a := by
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact Subtype.ext (inl_leftEndpoint (ofKernelEquiv q hq e) a)

theorem exists_realizing_extension (m : Mark A G E) :
    ∃ (N : Subgroup A) (T : GroupExtension E (A ⧸ N) G),
      mark T ⟨QuotientGroup.mk' N,QuotientGroup.mk'_surjective N⟩ = m := by
  obtain ⟨N,q,e,hq,hs,he⟩ := exists_quotient_realizing_pair m.1.val m.1.property m.2.val m.2.property
  refine ⟨N,ofKernelEquiv q hs e,(eq_iff _ _).mpr ⟨hq,?_⟩⟩
  intro a hx hy
  change leftEndpoint (ofKernelEquiv q hs e) ⟨(a : A ⧸ N),hx⟩ = m.2.val ⟨a,hy⟩
  exact (leftEndpoint_ofKernelEquiv q hs e ⟨(a : A ⧸ N),(hq a).trans hy⟩).trans (he ⟨a,hy⟩)

end Syxtek.CohenLenstra.ExtensionMarks
