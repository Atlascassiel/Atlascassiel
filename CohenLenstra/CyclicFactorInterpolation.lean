import Mathlib

/-! Removing a sufficiently long cyclic direct factor from the source
turns an integer combination of ordinary homomorphism counts into an
exact surjection count. Syxtek (@Atlascassiel), with Codex. -/

namespace Syxtek.CohenLenstra.CyclicFactorInterpolation

open scoped BigOperators Classical

noncomputable local instance subgroupIntervals {B : Type*} [Group B] [Finite B] :
    LocallyFiniteOrder (Subgroup B) := by
  let : Finite (Subgroup B) :=
    Finite.of_injective (fun S : Subgroup B => (S : Set B)) SetLike.coe_injective
  exact LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)

local instance finiteHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private def intoSubgroup {A B : Type*} [Group A] [Group B] (S : Subgroup B) :
    (A →* S) ≃ {f : A →* B // f.range ≤ S} where
  toFun g := ⟨S.subtype.comp g, by rintro _ ⟨x,rfl⟩; exact (g x).property⟩
  invFun f := f.val.codRestrict S (fun a => f.property ⟨a,rfl⟩)
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := Subtype.ext (MonoidHom.ext fun _ => rfl)

private theorem count_event {Y : Type*} [Fintype Y] (q : Y → Prop) :
    (Nat.card {x : Y // q x} : ℤ) = ∑ x : Y, if q x then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every homomorphism contributes once to the subgroup which is its image. -/
theorem surjections_by_inversion (A B : Type*) [Group A] [Finite A] [Group B] [Finite B] :
    (Nat.card {f : A →* B // Function.Surjective f} : ℤ) =
      ∑ H ∈ Finset.Iic (⊤ : Subgroup B),
        IncidenceAlgebra.mu ℤ H ⊤ * (Nat.card (A →* H) : ℤ) := by
  let : Fintype (A →* B) := Fintype.ofFinite _
  let exactImage (T : Subgroup B) : ℤ := ∑ f : A →* B, if f.range = T then 1 else 0
  let homs (S : Subgroup B) : ℤ := Nat.card (A →* S)
  have counts (S : Subgroup B) : homs S = ∑ T ∈ Finset.Iic S, exactImage T := by
    dsimp only [homs, exactImage]
    rw [Nat.card_congr (intoSubgroup S), count_event, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    simp
  have inv := IncidenceAlgebra.moebius_inversion_bot exactImage homs counts ⊤
  rw [count_event]
  simpa only [exactImage, homs, MonoidHom.range_eq_top] using inv

/-- The coefficients depend only on subgroups of the target. -/
noncomputable def adjusted (A B : Type*) [Group A] [Group B] [Finite B] : ℤ :=
  ∑ H ∈ Finset.Iic (⊤ : Subgroup B),
    IncidenceAlgebra.mu ℤ H ⊤ * (H.index : ℤ) * (Nat.card (A →* H) : ℤ)

theorem homs_from_cyclic (n : ℕ) (B : Type*) [CommGroup B] (kills : ∀ x : B, x^n = 1) :
    Nat.card (Multiplicative (ZMod n) →* B) = Nat.card B := by
  let V := Additive B
  have killed (v : V) : n • v = 0 := congrArg Additive.ofMul (kills v.toMul)
  have all (f : ℤ →+ V) : f (n : ℤ) = 0 := by
    rw [AddMonoidHom.apply_int]
    simpa using killed (f 1)
  let forget : {f : ℤ →+ V // f (n : ℤ) = 0} ≃ (ℤ →+ V) :=
    { toFun := Subtype.val, invFun := fun f => ⟨f, all f⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact Nat.card_congr (MonoidHom.toAdditiveRight.trans
    ((ZMod.lift n).symm.trans (forget.trans (zmultiplesHom V).symm)))

private def productHoms (C A B : Type*) [Group C] [Group A] [CommGroup B] :
    (C × A →* B) ≃ (C →* B) × (A →* B) where
  toFun f := (f.comp (MonoidHom.inl C A), f.comp (MonoidHom.inr C A))
  invFun f := f.1.coprod f.2
  left_inv := MonoidHom.coprod_unique
  right_inv f := Prod.ext (MonoidHom.coprod_comp_inl f.1 f.2) (MonoidHom.coprod_comp_inr f.1 f.2)

/-- If the order of a cyclic direct factor kills B, its removal reads off
the surjections from the remaining factors, with known multiplicity. -/
theorem remove_cyclic (n : ℕ) (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (kills : ∀ x : B, x^n = 1) :
    adjusted (Multiplicative (ZMod n) × A) B =
      (Nat.card B : ℤ) * (Nat.card {f : A →* B // Function.Surjective f} : ℤ) := by
  rw [adjusted, surjections_by_inversion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  have killed (x : S) : x^n = 1 := Subtype.ext (kills x.val)
  rw [Nat.card_congr (productHoms (Multiplicative (ZMod n)) A S), Nat.card_prod,
    homs_from_cyclic n S killed, Nat.cast_mul, ← S.index_mul_card, Nat.cast_mul]
  ring

/-- The remaining source is no larger than the target. The adjusted
measurement is supported on exactly the target's isomorphism class. -/
theorem reads_tail_type (n : ℕ) (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (kills : ∀ x : B, x^n = 1) (size : Nat.card A ≤ Nat.card B) :
    adjusted (Multiplicative (ZMod n) × A) B =
      if Nonempty (A ≃* B) then (Nat.card B : ℤ) * Nat.card (B ≃* B) else 0 := by
  let toIso : {f : A →* B // Function.Surjective f} ≃ (A ≃* B) :=
    { toFun := fun f => MulEquiv.ofBijective f.val (f.property.bijective_of_nat_card_le size)
      invFun := fun f => ⟨f.toMonoidHom, f.surjective⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => MulEquiv.ext fun _ => rfl }
  rw [remove_cyclic n A B kills, Nat.card_congr toIso]
  split_ifs with h
  · obtain ⟨e⟩ := h
    let eqv : (A ≃* B) ≃ (B ≃* B) :=
      { toFun := fun f => e.symm.trans f, invFun := fun f => e.trans f
        left_inv := fun f => MulEquiv.ext fun a => by simp
        right_inv := fun f => MulEquiv.ext fun b => by simp }
    rw [Nat.card_congr eqv]
  · let : IsEmpty (A ≃* B) := ⟨fun e => h ⟨e⟩⟩
    simp [Nat.card_of_isEmpty]

end Syxtek.CohenLenstra.CyclicFactorInterpolation
