import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Realizing a marked pair as a quotient

Given maps A onto G and ker(f) onto E, divide A by the kernel of the
second map. The resulting group maps onto G with kernel identified with
E, and the identification recovers the specified map on ker(f).
-/

namespace Syxtek.CohenLenstra

variable {A G E : Type*} [CommGroup A] [CommGroup G] [CommGroup E]

/-- The identification of the kernel records the original marking, so
this result applies to counting maps with specified endpoints. -/
theorem exists_quotient_realizing_pair (f : A →* G) (hf : Function.Surjective f)
    (b : f.ker →* E) (hb : Function.Surjective b) :
    ∃ (N : Subgroup A) (q : A ⧸ N →* G) (e : q.ker ≃* E)
      (hq : ∀ a : A, q (a : A ⧸ N) = f a), Function.Surjective q ∧
      ∀ a : f.ker, e ⟨((a : A) : A ⧸ N), (hq a).trans a.property⟩ = b a := by
  let N := b.ker.map f.ker.subtype
  have hN : N ≤ f.ker := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  let q := QuotientGroup.lift N f hN
  have hq (a : A) : q (a : A ⧸ N) = f a := rfl
  let l : f.ker →* q.ker := ((QuotientGroup.mk' N).comp f.ker.subtype).codRestrict _
    (fun a => (hq a).trans a.property)
  have hl : Function.Surjective l := by
    intro h
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective N (h : A ⧸ N)
    have hfa : f a = 1 := by
      change q (QuotientGroup.mk' N a) = 1
      rw [ha]
      exact h.property
    exact ⟨⟨a,hfa⟩, Subtype.ext ha⟩
  have hk : b.ker = l.ker := by
    ext a
    change b a = 1 ↔ l a = 1
    constructor
    · intro ha
      apply Subtype.ext
      change ((a : A) : A ⧸ N) = 1
      exact (QuotientGroup.eq_one_iff (N := N) (a : A)).mpr ⟨a,ha,rfl⟩
    · intro ha
      have hmem : (a : A) ∈ N :=
        (QuotientGroup.eq_one_iff (N := N) (a : A)).mp (congrArg Subtype.val ha)
      obtain ⟨y,hy,he⟩ := hmem
      have hya : y = a := Subtype.ext he
      change b y = 1 at hy
      exact hya ▸ hy
  let u := QuotientGroup.liftEquiv b.ker hl hk
  let z := QuotientGroup.liftEquiv b.ker hb rfl
  let e := u.symm.trans z
  refine ⟨N,q,e,hq,QuotientGroup.lift_surjective_of_surjective N f hf hN,?_⟩
  intro a
  change z (u.symm (l a)) = b a
  rw [show u.symm (l a) = (a : f.ker ⧸ b.ker) from u.symm_apply_apply (a : f.ker ⧸ b.ker)]
  rfl

/-- Any quotient map realizing the same pair has exactly the subgroup
above as its kernel. In particular its middle group is determined up to
isomorphism by the first isomorphism theorem. -/
theorem ker_of_quotient_realizing_pair {H : Type*} [CommGroup H]
    (f : A →* G) (b : f.ker →* E) (q : H →* G) (e : q.ker ≃* E)
    (v : A →* H) (hv : ∀ a, q (v a) = f a)
    (mark : ∀ a : f.ker, e ⟨v a, (hv a).trans a.property⟩ = b a) :
    v.ker = b.ker.map f.ker.subtype := by
  ext a
  constructor
  · intro ha
    have hva : v a = 1 := ha
    have hfa : f a = 1 := by rw [← hv, hva, map_one]
    let x : f.ker := ⟨a,hfa⟩
    refine ⟨x, ?_, rfl⟩
    change b x = 1
    rw [← mark]
    apply e.map_eq_one_iff.mpr
    exact Subtype.ext hva
  · rintro ⟨x,hx,rfl⟩
    have he := (mark x).trans hx
    exact congrArg Subtype.val (e.map_eq_one_iff.mp he)

end Syxtek.CohenLenstra
