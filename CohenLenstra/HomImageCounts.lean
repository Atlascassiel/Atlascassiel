import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting all homomorphisms by their image

Every homomorphism has one image subgroup and is surjective onto that
subgroup. This identity will convert the arithmetic estimates for
surjections into mixed moments of torsion sizes.
-/

namespace Syxtek.CohenLenstra

noncomputable def homWithImageEquiv {A B : Type*} [Group A] [Group B] (S : Subgroup B) :
    {f : A →* B // f.range = S} ≃ {h : A →* S // Function.Surjective h} where
  toFun f := by
    let g := f.val.codRestrict S (fun a => f.property.le (⟨a,rfl⟩ : f.val a ∈ f.val.range))
    refine ⟨g,fun x => ?_⟩
    obtain ⟨a,ha⟩ := (f.property.ge x.property)
    exact ⟨a,Subtype.ext ha⟩
  invFun h := ⟨S.subtype.comp h.val, by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (h.val a).property
    · intro hx
      obtain ⟨a,ha⟩ := h.property ⟨x,hx⟩
      exact ⟨a,congrArg Subtype.val ha⟩⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv h := Subtype.ext (MonoidHom.ext fun _ => rfl)

local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

@[instance_reducible] noncomputable def finiteSubgroups {B : Type*} [Group B] [Finite B] : Fintype (Subgroup B) := by
  have : Finite (Subgroup B) := Finite.of_injective (fun S : Subgroup B => (S : Set B)) SetLike.coe_injective
  exact Fintype.ofFinite _

attribute [local instance] finiteSubgroups

theorem card_homs_by_image (A B : Type*) [Group A] [Finite A] [Group B] [Finite B] :
    Nat.card (A →* B) = ∑ S : Subgroup B, Nat.card {h : A →* S // Function.Surjective h} := by
  let e := Equiv.sigmaFiberEquiv (fun f : A →* B => f.range)
  rw [← Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun S _ => Nat.card_congr (homWithImageEquiv S))

end Syxtek.CohenLenstra
