import CohenLenstra.MixedTorsionMoments
import CohenLenstra.TorsionCounts

/-!
# A bounded torsion profile identifies the Sylow subgroup

Once the kernels of two successive power maps agree in a finite p-group,
all later kernels agree as well. The complete profile determines ordinary
quotient counts and hence determines a finite abelian p-group.
-/

namespace Syxtek.CohenLenstra

open scoped Classical

private abbrev Layer (p j : ℕ) (A : Type*) [CommGroup A] := (powMonoidHom (p^j) : A →* A).ker
noncomputable def torsionProfile (p : ℕ) (A : Type*) [CommGroup A] (j : ℕ) : ℕ := Nat.card (Layer p j A)
private abbrev Onto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}
attribute [local instance] finiteSubgroups

private theorem layer_mono {p i j : ℕ} (A : Type*) [CommGroup A] (hij : i ≤ j) :
    Layer p i A ≤ Layer p j A := by
  intro x hx
  obtain ⟨m,hm⟩ := pow_dvd_pow p hij
  change x^(p^j) = 1
  rw [hm,pow_mul,show x^(p^i) = 1 from hx,one_pow]

theorem torsion_profile_sylow (p : ℕ) (A : Type*) [CommGroup A] (P : Sylow p A) (j : ℕ) :
    torsionProfile p A j = torsionProfile p P j := by
  let K := Layer p j A
  have hK : IsPGroup p K := fun x => ⟨j,Subtype.ext x.property⟩
  have hin : K ≤ (P : Subgroup A) := hK.le_sylow_of_normal P
  have he : K.subgroupOf (P : Subgroup A) = Layer p j P := by
    ext x
    change (x : A)^(p^j) = 1 ↔ x^(p^j) = 1
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hin).toEquiv).symm.trans
    (congrArg (fun S : Subgroup P => Nat.card S) he)

private theorem layer_top_of_stable {p k : ℕ} (A : Type*) [CommGroup A] [Finite A]
    (hA : IsPGroup p A) (stable : torsionProfile p A k = torsionProfile p A (k+1)) :
    Layer p k A = ⊤ := by
  have he : Layer p k A = Layer p (k+1) A :=
    Subgroup.eq_of_le_of_card_ge (layer_mono A (Nat.le_succ k)) stable.ge
  have reduce (x : A) (hx : x^(p^(k+1)) = 1) : x^(p^k) = 1 := by
    change x ∈ Layer p k A
    rw [he]
    exact hx
  have descend (n : ℕ) (x : A) (hx : x^(p^(k+n)) = 1) : x^(p^k) = 1 := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      apply reduce
      rw [pow_succ',pow_mul]
      apply ih (x^p)
      rw [← pow_mul,← pow_succ']
      exact hx
  apply top_unique
  intro x _
  obtain ⟨n,hn⟩ := hA x
  apply descend n
  rw [Nat.add_comm,pow_add,pow_mul,hn,one_pow]

private theorem top_layer_profile (p j : ℕ) (A : Type*) [CommGroup A]
    (h : Layer p j A = ⊤) : torsionProfile p A j = Nat.card A := by
  unfold torsionProfile
  rw [h]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

private theorem top_onto_card (V T : Type*) [CommGroup V] [CommGroup T] :
    Nat.card (Onto V (⊤ : Subgroup T)) = Nat.card (Onto V T) := by
  let e := (Subgroup.topEquiv : (⊤ : Subgroup T) ≃* T)
  apply Nat.card_congr (Equiv.subtypeEquiv e.monoidHomCongrRightEquiv (fun f => ?_))
  exact ⟨fun hf => e.surjective.comp hf, fun hf t => by
    obtain ⟨a,ha⟩ := hf (e t)
    exact ⟨a,e.injective ha⟩⟩

theorem card_surjections_of_profile_eq {p : ℕ} [Fact p.Prime]
    (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (h : ∀ j, torsionProfile p A j = torsionProfile p B j)
    (C : Type*) [CommGroup C] [Finite C] (hC : IsPGroup p C) :
    Nat.card (Onto A C) = Nat.card (Onto B C) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have homs (T : Type _) [CommGroup T] [Finite T] (ht : IsPGroup p T) :
      Nat.card (A →* T) = Nat.card (B →* T) := by
    obtain ⟨ι,_,j,⟨e⟩⟩ := exists_equiv_cyclic_factors p T ht
    rw [Nat.card_congr (e.monoidHomCongrRightEquiv (M := A)),
      Nat.card_congr (e.monoidHomCongrRightEquiv (M := B)),card_homs_cyclic_factors,card_homs_cyclic_factors]
    exact Finset.prod_congr rfl (fun i _ => h (j i))
  suffices allOrders : ∀ n (T : Type _) [CommGroup T] [Finite T], Nat.card T = n → IsPGroup p T →
      Nat.card (Onto A T) = Nat.card (Onto B T) by exact allOrders _ C rfl hC
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ hn ht
    let subs := (Finset.univ : Finset (Subgroup T)).erase ⊤
    have lower : ∑ S ∈ subs, Nat.card (Onto A S) = ∑ S ∈ subs, Nat.card (Onto B S) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hne := (Finset.mem_erase.mp hS).1
      have hlt := lt_of_le_of_ne S.card_le_card_group fun he => hne (S.eq_top_of_card_eq he)
      exact ih _ (hn ▸ hlt) S rfl (ht.to_subgroup S)
    have htA := Finset.sum_erase_add (Finset.univ : Finset (Subgroup T))
      (fun S => Nat.card (Onto A S)) (Finset.mem_univ ⊤)
    have htB := Finset.sum_erase_add (Finset.univ : Finset (Subgroup T))
      (fun S => Nat.card (Onto B S)) (Finset.mem_univ ⊤)
    have hab := homs T ht
    rw [card_homs_by_image,card_homs_by_image] at hab
    change (∑ S : Subgroup T, Nat.card (Onto A S)) = ∑ S : Subgroup T, Nat.card (Onto B S) at hab
    change (∑ S ∈ subs, Nat.card (Onto A S)) + Nat.card (Onto A (⊤ : Subgroup T)) = _ at htA
    change (∑ S ∈ subs, Nat.card (Onto B S)) + Nat.card (Onto B (⊤ : Subgroup T)) = _ at htB
    rw [top_onto_card] at htA htB
    rw [lower] at htA
    exact Nat.add_left_cancel (htA.trans (hab.trans htB.symm))

private def layerLift {U V : Type*} [CommGroup U] [CommGroup V] (f : U ≃* V)
    (p j : ℕ) (x : Layer p j U) : Layer p j V :=
  ⟨f x.val, by change (f x.val)^(p^j) = 1; rw [← map_pow,show x.val^(p^j) = 1 from x.property,map_one]⟩

theorem torsion_profile_congr {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (p j : ℕ) : torsionProfile p A j = torsionProfile p B j := by
  let eqv : Layer p j A ≃ Layer p j B :=
    { toFun := layerLift e p j
      invFun := layerLift e.symm p j
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact Nat.card_congr eqv

local instance profileFiniteHom (A B : Type*) [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

theorem p_group_iso_iff_bounded_profile (p k : ℕ) [Fact p.Prime]
    (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (ha : IsPGroup p A) (hb : IsPGroup p B) (kill : ∀ b : B, b^(p^k) = 1) :
    Nonempty (A ≃* B) ↔ ∀ j ≤ k+1, torsionProfile p A j = torsionProfile p B j := by
  constructor
  · rintro ⟨e⟩ j _
    exact torsion_profile_congr e p j
  · intro h
    have btop : Layer p k B = ⊤ := top_unique (fun b _ => kill b)
    have after (C : Type _) [CommGroup C] (hC : Layer p k C = ⊤) (j : ℕ) (hj : k ≤ j) :
        Layer p j C = ⊤ := top_unique (hC ▸ layer_mono C hj)
    have bcount (j : ℕ) (hj : k ≤ j) : torsionProfile p B j = Nat.card B :=
      top_layer_profile p j B (after B btop j hj)
    have astable : torsionProfile p A k = torsionProfile p A (k+1) := by
      rw [h k (Nat.le_succ _),h (k+1) le_rfl,bcount k le_rfl,bcount (k+1) (Nat.le_succ _)]
    have atop := layer_top_of_stable A ha astable
    have cards : Nat.card A = Nat.card B := by
      rw [← top_layer_profile p k A atop,← top_layer_profile p k B btop]
      exact h k (Nat.le_succ _)
    have allj (j : ℕ) : torsionProfile p A j = torsionProfile p B j := by
      by_cases hj : j ≤ k+1
      · exact h j hj
      · have hj' : k ≤ j := by omega
        have topA : Layer p j A = ⊤ := top_unique (atop ▸ layer_mono A hj')
        rw [top_layer_profile p j A topA,bcount j hj',cards]
    let : Nonempty (Onto B B) := ⟨⟨MonoidHom.id B,Function.surjective_id⟩⟩
    have hpos : 0 < Nat.card (Onto A B) := (card_surjections_of_profile_eq A B allj B hb) ▸ Nat.card_pos
    obtain ⟨f⟩ := (Nat.card_pos_iff.mp hpos).1
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    exact ⟨MulEquiv.ofBijective f.val ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨f.property,by simpa only [Nat.card_eq_fintype_card] using cards⟩)⟩

end Syxtek.CohenLenstra
