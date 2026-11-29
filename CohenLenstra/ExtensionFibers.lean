import CohenLenstra.ExtensionAutomorphisms

/-!
# Counting quotient maps with a fixed restriction to the kernel

Fix one surjection to the middle group of an extension. All other
surjections giving the same map to the quotient and the same map on the
kernel differ from it by a unique automorphism fixing both endpoints.
-/

namespace Syxtek.CohenLenstra

private abbrev EndpointAut {H G : Type*} [Group H] [Group G] (q : H →* G) :=
  {e : H ≃* H // (∀ x, q (e x) = q x) ∧ (∀ x : q.ker, e x = (x : H))}

private abbrev CompatibleLifts {A H G : Type*} [Group A] [Group H] [Group G]
    (q : H →* G) (v : A →* H) :=
  {w : A →* H // Function.Surjective w ∧ (∀ a, q (w a) = q (v a)) ∧
    (∀ a : (q.comp v).ker, w a = v a)}

/-- This part holds for arbitrary groups. The chosen lift specifies a
point in the set of compatible surjections. -/
noncomputable def extensionAutEquivLifts {A H G : Type*} [Group A] [Group H] [Group G]
    (q : H →* G) (v : A →* H) (hv : Function.Surjective v) :
    EndpointAut q ≃ CompatibleLifts q v := by
  let make (e : EndpointAut q) : CompatibleLifts q v :=
    ⟨e.val.toMonoidHom.comp v, e.val.surjective.comp hv,
      fun a => e.property.1 (v a), fun a => e.property.2 ⟨v a,a.property⟩⟩
  apply Equiv.ofBijective make
  constructor
  · intro e₁ e₂ he
    apply Subtype.ext
    ext h
    obtain ⟨a,rfl⟩ := hv h
    exact congrArg (fun w : CompatibleLifts q v => w.val a) he
  · intro w
    have hk : v.ker = w.val.ker := by
      ext a
      change v a = 1 ↔ w.val a = 1
      constructor
      · intro ha
        exact (w.property.2.2 ⟨a, by change q (v a) = 1; rw [ha, map_one]⟩).trans ha
      · intro ha
        have hqa : q (v a) = 1 := by rw [← w.property.2.1 a, ha, map_one]
        exact (w.property.2.2 ⟨a,hqa⟩).symm.trans ha
    let u := QuotientGroup.liftEquiv v.ker hv rfl
    let z := QuotientGroup.liftEquiv v.ker w.property.1 hk
    let e := u.symm.trans z
    have he (a : A) : e (v a) = w.val a := by
      change z (u.symm (v a)) = w.val a
      rw [show u.symm (v a) = (a : A ⧸ v.ker) from u.symm_apply_apply (a : A ⧸ v.ker)]
      rfl
    have hq (h : H) : q (e h) = q h := by
      obtain ⟨a,rfl⟩ := hv h
      rw [he, w.property.2.1]
    have hfix (h : q.ker) : e h = (h : H) := by
      obtain ⟨a,ha⟩ := hv h
      have hm : a ∈ (q.comp v).ker := by change q (v a) = 1; rw [ha]; exact h.property
      rw [← ha, he]
      exact w.property.2.2 ⟨a,hm⟩
    refine ⟨⟨e,hq,hfix⟩, Subtype.ext (MonoidHom.ext fun a => ?_)⟩
    exact he a

/-- In an abelian extension, every nonempty fiber has this exact size. -/
theorem card_compatible_lifts {A H G : Type*} [Group A] [CommGroup H] [CommGroup G]
    (q : H →* G) (hq : Function.Surjective q) (v : A →* H) (hv : Function.Surjective v) :
    Nat.card {w : A →* H // Function.Surjective w ∧ (∀ a, q (w a) = q (v a)) ∧
      (∀ a : (q.comp v).ker, w a = v a)} = Nat.card (G →* q.ker) :=
  (Nat.card_congr (extensionAutEquivLifts q v hv)).symm.trans (card_extension_aut q hq)

end Syxtek.CohenLenstra
