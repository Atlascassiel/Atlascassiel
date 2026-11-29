import CohenLenstra.ExtensionFibers

/-!
# The pair of quotient maps attached to an ordinary surjection

A surjection to the middle of an extension determines a surjection to
the quotient and a surjection from its kernel to the specified left
endpoint. For a fixed extension all nonempty fibers have equal size.
-/

namespace Syxtek.CohenLenstra.ExtensionMarks

abbrev Onto (A G : Type*) [Group A] [Group G] := {f : A →* G // Function.Surjective f}
abbrev Mark (A G E : Type*) [Group A] [Group G] [Group E] := Σ f : Onto A G, Onto f.val.ker E

variable {A G E H : Type*} [Group A] [Group G] [Group E] [Group H]

private def restriction (q : H →* G) (v : A →* H) : (q.comp v).ker →* q.ker :=
  (v.comp (q.comp v).ker.subtype).codRestrict q.ker (fun a => a.property)

private theorem restriction_onto (q : H →* G) (v : Onto A H) :
    Function.Surjective (restriction q v.val) := by
  intro k
  obtain ⟨a,ha⟩ := v.property k
  have hk : a ∈ (q.comp v.val).ker := by change q (v.val a) = 1; rw [ha]; exact k.property
  exact ⟨⟨a,hk⟩,Subtype.ext ha⟩

def ofSurjection (q : H →* G) (hq : Function.Surjective q) (e : q.ker ≃* E)
    (v : Onto A H) : Mark A G E :=
  ⟨⟨q.comp v.val,hq.comp v.property⟩,
   ⟨e.toMonoidHom.comp (restriction q v.val),e.surjective.comp (restriction_onto q v)⟩⟩

theorem eq_iff (m n : Mark A G E) : m = n ↔
    (∀ x, m.1.val x = n.1.val x) ∧
    ∀ x (hm : x ∈ m.1.val.ker) (hn : x ∈ n.1.val.ker),
      m.2.val ⟨x,hm⟩ = n.2.val ⟨x,hn⟩ := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  · rcases m with ⟨⟨f,hf⟩,⟨b,hb⟩⟩
    rcases n with ⟨⟨g,hg⟩,⟨c,hc⟩⟩
    rintro ⟨hh,he⟩
    have hfg : f = g := MonoidHom.ext hh
    subst g
    have hbc : b = c := MonoidHom.ext fun x => he x x.property x.property
    subst c
    rfl

theorem ofSurjection_eq_iff (q : H →* G) (hq : Function.Surjective q)
    (e : q.ker ≃* E) (v w : Onto A H) :
    ofSurjection q hq e v = ofSurjection q hq e w ↔
      (∀ a, q (v.val a) = q (w.val a)) ∧ ∀ a : (q.comp w.val).ker, v.val a = w.val a := by
  rw [eq_iff]
  constructor
  · rintro ⟨h,he⟩
    refine ⟨h, fun a => ?_⟩
    have hv : a.val ∈ (q.comp v.val).ker := (h a).trans a.property
    have hh := he a hv a.property
    exact congrArg Subtype.val (e.injective hh)
  · rintro ⟨h,he⟩
    refine ⟨h, fun x hx hy => ?_⟩
    exact congrArg e (Subtype.ext (he ⟨x,hy⟩))

theorem card_fiber {A G E H : Type*} [Group A] [CommGroup G] [CommGroup E] [CommGroup H]
    (q : H →* G) (hq : Function.Surjective q) (e : q.ker ≃* E) (v : Onto A H) :
    Nat.card {w : Onto A H // ofSurjection q hq e w = ofSurjection q hq e v} =
      Nat.card (G →* E) := by
  let eqv : {w : Onto A H // ofSurjection q hq e w = ofSurjection q hq e v} ≃
      {w : A →* H // Function.Surjective w ∧ (∀ a, q (w a) = q (v.val a)) ∧
        (∀ a : (q.comp v.val).ker, w a = v.val a)} :=
    { toFun := fun ⟨w,hw⟩ => ⟨w.val,w.property,(ofSurjection_eq_iff q hq e w v).mp hw⟩
      invFun := fun ⟨w,hw⟩ =>
        ⟨⟨w,hw.1⟩,(ofSurjection_eq_iff q hq e ⟨w,hw.1⟩ v).mpr hw.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv, card_compatible_lifts q hq v.val v.property]
  exact Nat.card_congr e.monoidHomCongrRightEquiv

end Syxtek.CohenLenstra.ExtensionMarks
