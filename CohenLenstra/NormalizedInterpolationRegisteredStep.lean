import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H2_R1
import Mathlib

/-! Fixed-order interpolation for imaginary quadratic class groups.
Syxtek (@Atlascassiel), with Codex. We prove the full finite-group
hypothesis of the proper-quotient reduction. Finite abelian duality,
the structure theorem and subgroup inversion give the interpolation.
Counting epimorphisms through finite-index quotients of a free integer
lattice gives its fixed-order Hall normalization. The arithmetic limit
over imaginary quadratic fields is the other hypothesis of the parent.
The classical weights are due to Hall and Cohen–Lenstra. Credit to the
Mathlib contributors for the finite-group and lattice results. -/

noncomputable section


namespace Syxtek.CohenLenstra

open scoped Classical

private noncomputable def charactersInRoots (n : ℕ) (A : Type*) [CommGroup A] :
    (A →* rootsOfUnity n ℂ) ≃ {f : A →* ℂˣ // ∀ x, (f x)^n = 1} where
  toFun f := ⟨(rootsOfUnity n ℂ).subtype.comp f, fun x => (f x).property⟩
  invFun f := f.val.codRestrict (rootsOfUnity n ℂ) f.property
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

theorem card_characters_in_roots (n : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* rootsOfUnity n ℂ) = Nat.card (powMonoidHom n : A →* A).ker := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  let tr : {f : A →* ℂˣ // ∀ x, (f x)^n = 1} ≃
      (powMonoidHom n : A →* A).ker :=
    Equiv.subtypeEquiv e.toEquiv (fun x => by
      change (∀ a, (x a)^n = 1) ↔ (e x)^n = 1
      rw [← map_pow, e.map_eq_one_iff]
      exact ⟨fun h => MonoidHom.ext (fun a => by simpa using h a),
        fun h a => by simpa using congrArg (fun f : A →* ℂˣ => f a) h⟩)
  exact Nat.card_congr ((charactersInRoots n A).trans tr)

end Syxtek.CohenLenstra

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

private noncomputable abbrev finiteSubgroups {B : Type*} [Group B] [Finite B] : Fintype (Subgroup B) := by
  have : Finite (Subgroup B) := Finite.of_injective (fun S : Subgroup B => (S : Set B)) SetLike.coe_injective
  exact Fintype.ofFinite _

local instance imageSubgroupEnumeration {B : Type*} [Group B] [Finite B] : Fintype (Subgroup B) :=
  finiteSubgroups

theorem card_homs_by_image (A B : Type*) [Group A] [Finite A] [Group B] [Finite B] :
    Nat.card (A →* B) = ∑ S : Subgroup B, Nat.card {h : A →* S // Function.Surjective h} := by
  let e := Equiv.sigmaFiberEquiv (fun f : A →* B => f.range)
  rw [← Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun S _ => Nat.card_congr (homWithImageEquiv S))

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

abbrev CyclicFactors (p : ℕ) {ι : Type} (j : ι → ℕ) :=
  (i : ι) → Multiplicative (ZMod (p ^ j i))

private theorem card_cyclic_factor (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card,ZMod.card]

private def homPiEquiv (A : Type*) [Group A] {ι : Type*} (C : ι → Type*) [∀ i, Group (C i)] :
    (A →* ((i : ι) → C i)) ≃ ((i : ι) → A →* C i) where
  toFun f i := (Pi.evalMonoidHom C i).comp f
  invFun f := MonoidHom.pi f
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := funext fun _ => MonoidHom.ext fun _ => rfl

theorem card_homs_cyclic_factors (p : ℕ) [NeZero p] {ι : Type} [Fintype ι] (j : ι → ℕ)
    (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* CyclicFactors p j) = ∏ i, Nat.card (powMonoidHom (p ^ j i) : A →* A).ker := by
  let C (i : ι) := Multiplicative (ZMod (p ^ j i))
  rw [Nat.card_congr (homPiEquiv A C),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let e : C i ≃* rootsOfUnity (p ^ j i) ℂ := mulEquivOfCyclicCardEq
    ((card_cyclic_factor _).trans (Complex.card_rootsOfUnity _).symm)
  rw [Nat.card_congr e.monoidHomCongrRightEquiv,card_characters_in_roots]

theorem exists_equiv_cyclic_factors (p : ℕ) [Fact p.Prime] (B : Type*) [CommGroup B]
    [Finite B] (hg : IsPGroup p B) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → ℕ), Nonempty (B ≃* CyclicFactors p j) := by
  classical
  obtain ⟨ι,_,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
  have powers (i : ι) : ∃ k, n i = p ^ k := by
    let C (i : ι) := Multiplicative (ZMod (n i))
    let q := Pi.evalMonoidHom C i
    have hq : Function.Surjective q := fun a => ⟨Pi.mulSingle i a, Pi.mulSingle_eq_same i a⟩
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    obtain ⟨k,hk⟩ := (hg.of_surjective (q.comp e.toMonoidHom) (hq.comp e.surjective)).exists_card_eq
    exact ⟨k,(card_cyclic_factor (n i)).symm.trans hk⟩
  choose j hj using powers
  let ef (i : ι) : Multiplicative (ZMod (n i)) ≃* Multiplicative (ZMod (p ^ j i)) := by
    rw [← hj i]
  exact ⟨ι,inferInstance,j,⟨e.trans (MulEquiv.piCongrRight ef)⟩⟩

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped Classical

private abbrev Layer (p j : ℕ) (A : Type*) [CommGroup A] := (powMonoidHom (p^j) : A →* A).ker
noncomputable def torsionProfile (p : ℕ) (A : Type*) [CommGroup A] (j : ℕ) : ℕ := Nat.card (Layer p j A)
private abbrev ProfileOnto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}
local instance profileSubgroupEnumeration {B : Type*} [Group B] [Finite B] : Fintype (Subgroup B) :=
  finiteSubgroups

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
    Nat.card (ProfileOnto V (⊤ : Subgroup T)) = Nat.card (ProfileOnto V T) := by
  let e := (Subgroup.topEquiv : (⊤ : Subgroup T) ≃* T)
  apply Nat.card_congr (Equiv.subtypeEquiv e.monoidHomCongrRightEquiv (fun f => ?_))
  exact ⟨fun hf => e.surjective.comp hf, fun hf t => by
    obtain ⟨a,ha⟩ := hf (e t)
    exact ⟨a,e.injective ha⟩⟩

theorem card_surjections_of_profile_eq {p : ℕ} [Fact p.Prime]
    (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (h : ∀ j, torsionProfile p A j = torsionProfile p B j)
    (C : Type*) [CommGroup C] [Finite C] (hC : IsPGroup p C) :
    Nat.card (ProfileOnto A C) = Nat.card (ProfileOnto B C) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have homs (T : Type _) [CommGroup T] [Finite T] (ht : IsPGroup p T) :
      Nat.card (A →* T) = Nat.card (B →* T) := by
    obtain ⟨ι,_,j,⟨e⟩⟩ := exists_equiv_cyclic_factors p T ht
    rw [Nat.card_congr (e.monoidHomCongrRightEquiv (M := A)),
      Nat.card_congr (e.monoidHomCongrRightEquiv (M := B)),card_homs_cyclic_factors,card_homs_cyclic_factors]
    exact Finset.prod_congr rfl (fun i _ => h (j i))
  suffices allOrders : ∀ n (T : Type _) [CommGroup T] [Finite T], Nat.card T = n → IsPGroup p T →
      Nat.card (ProfileOnto A T) = Nat.card (ProfileOnto B T) by exact allOrders _ C rfl hC
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ hn ht
    let subs := (Finset.univ : Finset (Subgroup T)).erase ⊤
    have lower : ∑ S ∈ subs, Nat.card (ProfileOnto A S) = ∑ S ∈ subs, Nat.card (ProfileOnto B S) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hne := (Finset.mem_erase.mp hS).1
      have hlt := lt_of_le_of_ne S.card_le_card_group fun he => hne (S.eq_top_of_card_eq he)
      exact ih _ (hn ▸ hlt) S rfl (ht.to_subgroup S)
    have htA := Finset.sum_erase_add (Finset.univ : Finset (Subgroup T))
      (fun S => Nat.card (ProfileOnto A S)) (Finset.mem_univ ⊤)
    have htB := Finset.sum_erase_add (Finset.univ : Finset (Subgroup T))
      (fun S => Nat.card (ProfileOnto B S)) (Finset.mem_univ ⊤)
    have hab := homs T ht
    rw [card_homs_by_image,card_homs_by_image] at hab
    change (∑ S : Subgroup T, Nat.card (ProfileOnto A S)) = ∑ S : Subgroup T, Nat.card (ProfileOnto B S) at hab
    change (∑ S ∈ subs, Nat.card (ProfileOnto A S)) + Nat.card (ProfileOnto A (⊤ : Subgroup T)) = _ at htA
    change (∑ S ∈ subs, Nat.card (ProfileOnto B S)) + Nat.card (ProfileOnto B (⊤ : Subgroup T)) = _ at htB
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
    let : Nonempty (ProfileOnto B B) := ⟨⟨MonoidHom.id B,Function.surjective_id⟩⟩
    have hpos : 0 < Nat.card (ProfileOnto A B) := (card_surjections_of_profile_eq A B allj B hb) ▸ Nat.card_pos
    obtain ⟨f⟩ := (Nat.card_pos_iff.mp hpos).1
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    exact ⟨MulEquiv.ofBijective f.val ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨f.property,by simpa only [Nat.card_eq_fintype_card] using cards⟩)⟩

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra
abbrev CyclicRow (p e : ℕ) := rootsOfUnity ((p^e)*p) ℂ
abbrev RowProduct (p : ℕ) {k : ℕ} (e : Fin k → ℕ) := (i : Fin k) → CyclicRow p (e i)
end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

private theorem not_onto_roots_iff {A : Type*} [Group A]
    (p j : ℕ) [Fact p.Prime] (f : A →* rootsOfUnity (p^(j+1)) ℂ) :
    ¬ Function.Surjective f ↔ ∀ x, (f x : ℂˣ)^(p^j) = 1 := by
  have hp := (Fact.out : p.Prime)
  let : NeZero p := ⟨hp.ne_zero⟩
  let B := rootsOfUnity (p^(j+1)) ℂ
  have hb : Nat.card B = p^(j+1) := Complex.card_rootsOfUnity _
  constructor
  · intro h
    have hd := f.range.card_subgroup_dvd_card
    rw [hb] at hd
    obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hne : i ≠ j+1 := by
      rintro rfl
      exact h (MonoidHom.range_eq_top.mp (f.range.eq_top_of_card_eq (he.trans hb.symm)))
    have hd' : Nat.card f.range ∣ p^j := he ▸ pow_dvd_pow p (by omega : i ≤ j)
    obtain ⟨m, hm⟩ := hd'
    intro x
    let y : f.range := ⟨f x, x, rfl⟩
    have hy : y^(p^j) = 1 := by rw [hm, pow_mul, pow_card_eq_one', one_pow]
    exact congrArg (fun a : f.range => (a.val : ℂˣ)) hy
  · intro h hs
    have hk (y : B) : (y : ℂˣ)^(p^j) = 1 := by
      obtain ⟨x,rfl⟩ := hs y
      exact h x
    let down (y : B) : rootsOfUnity (p^j) ℂ := ⟨y.val, hk y⟩
    have hinj : Function.Injective down := fun _ _ he =>
      Subtype.ext (congrArg (fun a : rootsOfUnity (p^j) ℂ => (a : ℂˣ)) he)
    have hc := Nat.card_le_card_of_injective down hinj
    rw [hb, Complex.card_rootsOfUnity] at hc
    exact (not_lt_of_ge hc) (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j))

/-- Failing to map onto level j+1 is equivalent to mapping into level j. -/
private noncomputable def mapsIntoLowerRoots {A : Type*} [Group A] (p j : ℕ) [Fact p.Prime] :
    {f : A →* rootsOfUnity (p^(j+1)) ℂ // ¬ Function.Surjective f} ≃
      (A →* rootsOfUnity (p^j) ℂ) where
  toFun f := ((rootsOfUnity (p^(j+1)) ℂ).subtype.comp f.val).codRestrict _
    ((not_onto_roots_iff p j f.val).mp f.property)
  invFun g :=
    let inc := Subgroup.inclusion (rootsOfUnity_le_of_dvd (M := ℂ) (pow_dvd_pow p (Nat.le_succ j)))
    ⟨inc.comp g, (not_onto_roots_iff p j (inc.comp g)).mpr fun x => (g x).property⟩
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv g := by ext x; rfl

theorem card_surjections_cyclic_prime_power (p j : ℕ) [Fact p.Prime]
    (A : Type*) [CommGroup A] [Finite A] :
    Nat.card {f : A →* rootsOfUnity (p^(j+1)) ℂ // Function.Surjective f} =
      Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker -
      Nat.card (powMonoidHom (p^j) : A →* A).ker := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let B := rootsOfUnity (p^(j+1)) ℂ
  let : Finite (A →* B) :=
    Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective
  let : Fintype (A →* B) := Fintype.ofFinite _
  have hc : Nat.card {f : A →* B // ¬ ¬ Function.Surjective f} =
      Nat.card (A →* B) - Nat.card {f : A →* B // ¬ Function.Surjective f} := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl (fun f : A →* B => ¬ Function.Surjective f)
  simp only [not_not] at hc
  rw [hc, Nat.card_congr (mapsIntoLowerRoots (A := A) p j),
    card_characters_in_roots, card_characters_in_roots]

/-- A character misses the full cyclic target exactly when its top
prime-order character is trivial. -/
theorem not_surjective_to_cyclic_power_iff {A : Type*} [Group A] (p j : ℕ) [Fact p.Prime]
    (f : A →* rootsOfUnity (p^(j+1)) ℂ) :
    ¬ Function.Surjective f ↔ ∀ a, (f a : ℂˣ)^(p^j) = 1 :=
  not_onto_roots_iff p j f

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def rowRank {m : ℕ} (e : Fin m → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => j ≤ e i).card

theorem row_rank_antitone {m : ℕ} (e : Fin m → ℕ) : Antitone (rowRank e) := by
  intro i j hij
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij.trans (Finset.mem_filter.mp ha).2⟩

theorem sum_min_row_lengths {m : ℕ} (e : Fin m → ℕ) (j : ℕ) :
    (∑ i, min (e i+1) j) = ∑ t ∈ Finset.range j, rowRank e t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step (i : Fin m) : min (e i+1) (j+1) = min (e i+1) j + if j ≤ e i then 1 else 0 := by
      split <;> omega
    rw [Finset.sum_range_succ,← ih]
    simp [step,Finset.sum_add_distrib,rowRank]

theorem profile_row_product (p : ℕ) [Fact p.Prime] {m : ℕ} (e : Fin m → ℕ) (j : ℕ) :
    torsionProfile p (RowProduct p e) j = p^(∑ t ∈ Finset.range j, rowRank e t) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C (i : Fin m) := CyclicRow p (e i)
  let V (i : Fin m) := (powMonoidHom (p^j) : C i →* C i).ker
  let eqv : (powMonoidHom (p^j) : RowProduct p e →* RowProduct p e).ker ≃ ((i : Fin m) → V i) :=
    { toFun := fun b i => ⟨b.val i,congrFun b.property i⟩
      invFun := fun a => ⟨fun i => (a i).val,funext (fun i => (a i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card (i : Fin m) : Nat.card (V i) = p^min (e i+1) j := by
    change Nat.card (powMonoidHom (p^j) : CyclicRow p (e i) →* CyclicRow p (e i)).ker = _
    rw [IsCyclic.card_powMonoidHom_ker,Complex.card_rootsOfUnity,← pow_succ]
    rcases le_total (e i+1) j with h | h
    · rw [min_eq_left h,Nat.gcd_eq_left (pow_dvd_pow p h)]
    · rw [min_eq_right h,Nat.gcd_eq_right (pow_dvd_pow p h)]
  rw [torsionProfile,Nat.card_congr eqv,Nat.card_pi]
  simp only [card,Finset.prod_pow_eq_pow_sum,sum_min_row_lengths]

theorem exists_ordered_row_product (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) : ∃ (m : ℕ) (e : Fin m → ℕ), Antitone e ∧ Nonempty (G ≃* RowProduct p e) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι,_,n,hn,⟨orig⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let C (i : ι) := Multiplicative (ZMod (n i))
  have cards (i : ι) : Nat.card (C i) = n i := by
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    change Nat.card (ZMod (n i)) = n i
    rw [Nat.card_eq_fintype_card,ZMod.card]
  have powers (i : ι) : ∃ j, n i = p^j*p := by
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    let q := Pi.evalMonoidHom C i
    have hq : Function.Surjective q := fun x => ⟨Pi.mulSingle i x,Pi.mulSingle_eq_same i x⟩
    obtain ⟨d,hd⟩ := (hg.of_surjective (q.comp orig.toMonoidHom) (hq.comp orig.surjective)).exists_card_eq
    have h := (cards i).symm.trans hd
    cases d with
    | zero => simp at h; exact False.elim ((hn i).ne' h)
    | succ j => exact ⟨j,by simpa [pow_succ] using h⟩
  choose lengths hlen using powers
  let equivs (i : ι) : C i ≃* CyclicRow p (lengths i) := by
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    exact mulEquivOfCyclicCardEq ((cards i).trans ((hlen i).trans (Complex.card_rootsOfUnity _).symm))
  let m := Fintype.card ι
  let index : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let vals : Fin m → ℕᵒᵈ := fun i => lengths (index i)
  let sorted := (Tuple.sort vals).trans index
  let rows (i : Fin m) := lengths (sorted i)
  have ant : Antitone rows := Tuple.monotone_sort vals
  let reorder : ((i : ι) → CyclicRow p (lengths i)) ≃* RowProduct p rows :=
    { toEquiv := Equiv.piCongrLeft' (fun i => CyclicRow p (lengths i)) sorted.symm
      map_mul' := fun _ _ => rfl }
  exact ⟨m,rows,ant,⟨orig.trans ((MulEquiv.piCongrRight equivs).trans reorder)⟩⟩

theorem row_rank_terminates {m : ℕ} (e : Fin m → ℕ) :
    rowRank e (1+∑ i, e i) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have le := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (e j)) (Finset.mem_univ i)
  have contra := (Finset.mem_filter.mp hi).2
  omega

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra.HalfOrderTorsion

open scoped BigOperators

/-- Past the halfway point the profile increases by one at each layer
until it reaches the full order exponent. -/
theorem clipped_sum {ι : Type*} [Fintype ι] (e : ι → ℕ) {k j : ℕ}
    (total : ∑ i, e i = k) (hj : k / 2 ≤ j) :
    (∑ i, min (e i) j) = min k ((∑ i, min (e i) (k / 2)) + (j - k / 2)) := by
  classical
  by_cases allSmall : ∀ i, e i ≤ k / 2
  · have full (u : ℕ) (hu : k / 2 ≤ u) : (∑ i, min (e i) u) = k := by
      simpa only [min_eq_left ((allSmall _).trans hu)] using total
    rw [full j hj, full _ le_rfl]
    omega
  push Not at allSmall
  obtain ⟨i, hi⟩ := allSmall
  let s := (Finset.univ : Finset ι).erase i
  have split (f : ι → ℕ) : (∑ b ∈ s, f b) + f i = ∑ b, f b :=
    Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have remainder := (split e).trans total
  have small (b : ι) (hb : b ∈ s) : e b ≤ k / 2 := by
    have bound := Finset.single_le_sum (fun a (_ : a ∈ s) => Nat.zero_le (e a)) hb
    omega
  have clipped (u : ℕ) (hu : k / 2 ≤ u) :
      (∑ b, min (e b) u) = (∑ b ∈ s, e b) + min (e i) u := by
    rw [← split (fun b => min (e b) u)]
    exact congrArg (· + min (e i) u)
      (Finset.sum_congr rfl fun b hb => min_eq_left ((small b hb).trans hu))
  rw [clipped j hj, clipped _ le_rfl]
  omega

/-- The cardinality of each higher torsion subgroup is forced by the
cardinality at the halfway point and the full group order. -/
theorem higher_torsion_card (p : ℕ) [Fact p.Prime] {k j : ℕ}
    (A : Type*) [CommGroup A] [Finite A] (ha : IsPGroup p A)
    (orderA : Nat.card A = p^k) (hj : k / 2 ≤ j) :
    torsionProfile p A j =
      p ^ min k ((torsionProfile p A (k / 2)).factorization p + (j - k / 2)) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, e, _, ⟨v⟩⟩ := exists_ordered_row_product p A ha
  have orderRows : Nat.card (RowProduct p e) = p^(∑ i, (e i + 1)) := by
    change Nat.card ((i : Fin m) → rootsOfUnity (p^(e i)*p) ℂ) = _
    rw [Nat.card_pi]
    simp only [Complex.card_rootsOfUnity, ← pow_succ, Finset.prod_pow_eq_pow_sum]
  have orderEq := orderRows.symm.trans ((Nat.card_congr v.toEquiv).symm.trans orderA)
  have total := congrArg (fun n : ℕ => n.factorization p) orderEq
  simp only [Nat.factorization_pow_self (Fact.out : p.Prime)] at total
  have profile (t : ℕ) : torsionProfile p A t = p^(∑ i, min (e i + 1) t) := by
    rw [torsion_profile_congr v, profile_row_product, ← sum_min_row_lengths]
  rw [profile j, profile (k / 2), Nat.factorization_pow_self (Fact.out : p.Prime)]
  exact congrArg (p ^ ·) (clipped_sum (fun i => e i + 1) total hj)

/-- For groups of the same known order, the first floor(k/2) torsion
counts identify the isomorphism type. -/
theorem iso_iff_half_torsion (p : ℕ) [Fact p.Prime] (k : ℕ)
    (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (ha : IsPGroup p A) (hb : IsPGroup p B)
    (orderA : Nat.card A = p^k) (orderB : Nat.card B = p^k) :
    Nonempty (A ≃* B) ↔ ∀ j ≤ k / 2, torsionProfile p A j = torsionProfile p B j := by
  constructor
  · rintro ⟨v⟩ j _
    exact torsion_profile_congr v p j
  · intro h
    apply (p_group_iso_iff_bounded_profile p k A B ha hb (fun b => by
      rw [← orderB]; exact pow_card_eq_one')).mpr
    intro j _
    rcases le_total j (k / 2) with hj | hj
    · exact h j hj
    · rw [higher_torsion_card p A ha orderA hj, higher_torsion_card p B hb orderB hj,
        h _ le_rfl]

end Syxtek.CohenLenstra.HalfOrderTorsion

namespace Syxtek.CohenLenstra

theorem card_surjections_sylow (p : ℕ) [Fact p.Prime] {A B : Type*}
    [CommGroup A] [Finite A] [Group B] [Finite B] (P : Sylow p A) (hB : IsPGroup p B) :
    Nat.card {f : A →* B // Function.Surjective f} =
      Nat.card {g : P →* B // Function.Surjective g} := by
  classical
  obtain ⟨K,hK⟩ := Subgroup.exists_right_complement'_of_coprime P.card_coprime_index
  let u := hK.QuotientMulEquiv
  let r : A →* P := u.toMonoidHom.comp (QuotientGroup.mk' K)
  have hr (x : P) : r x = x := by
    change u ((x : A) : A ⧸ K) = x
    apply u.symm.injective
    rw [u.symm_apply_apply]
    rfl
  obtain ⟨j,hj⟩ := hB.exists_card_eq
  have cop : (Nat.card K).Coprime (Nat.card B) := by
    rw [← hK.symm.index_eq_card,hj]
    exact (Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index
  have kills (f : A →* B) (y : K) : f y = 1 := by
    have hpow : (f (y : A))^(Nat.card K) = 1 := by
      change ((f.comp K.subtype) y)^(Nat.card K) = 1
      rw [← map_pow,pow_card_eq_one',map_one]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
      (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard _))
  let restrict (f : A →* B) := f.comp P.toSubgroup.subtype
  have inj : Function.Injective restrict := by
    intro f g h
    ext a
    obtain ⟨⟨x,y⟩,rfl⟩ := hK.2 a
    change f ((x : A)*(y : A)) = g ((x : A)*(y : A))
    rw [map_mul,map_mul,kills f,kills g]
    exact congrArg (fun v : P →* B => v x * 1) h
  have onto : Function.Surjective restrict := by
    intro g
    refine ⟨g.comp r,MonoidHom.ext fun x => ?_⟩
    exact congrArg g (hr x)
  let e := Equiv.ofBijective restrict ⟨inj,onto⟩
  apply Nat.card_congr (Equiv.subtypeEquiv e (fun f => ?_))
  constructor
  · intro hf b
    obtain ⟨a,ha⟩ := hf b
    obtain ⟨⟨x,y⟩,rfl⟩ := hK.2 a
    change f ((x : A)*(y : A)) = b at ha
    rw [map_mul,kills f,mul_one] at ha
    exact ⟨x,ha⟩
  · intro hf b
    obtain ⟨x,hx⟩ := hf b
    exact ⟨(x : A),hx⟩

end Syxtek.CohenLenstra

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

namespace Syxtek.CohenLenstra.FixedOrderInterpolation

open scoped BigOperators Classical
open CyclicFactorInterpolation

/-- The coordinate which selects exactly one group type. -/
noncomputable def indicator {ι : Type*} (i : ι) : ι → ℝ :=
  fun j => if j = i then 1 else 0

private theorem triangular_span {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (degree : ι → ℕ) (row : ι → ι → ℝ) (inside : ∀ i, row i ∈ S)
    (diag : ∀ i, row i i ≠ 0)
    (zero : ∀ i j, degree i ≤ degree j → j ≠ i → row i j = 0) :
    ∀ i, indicator i ∈ S := by
  suffices induct : ∀ n i, degree i = n → indicator i ∈ S by
    exact fun i => induct (degree i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    let lower := Finset.univ.filter fun j => degree j < degree i
    have lower_mem : (∑ j ∈ lower, row i j • indicator j) ∈ S := by
      refine S.sum_mem fun j hj => S.smul_mem _ (ih _ ?_ j rfl)
      simpa [hi] using (Finset.mem_filter.mp hj).2
    have diff : row i - (∑ j ∈ lower, row i j • indicator j) = row i i • indicator i := by
      funext j
      by_cases eq : j = i
      · subst j
        simp [lower, indicator, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      · by_cases small : degree j < degree i
        · simp [lower, indicator, eq, small, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        · simp [lower, indicator, eq, small, zero i j (Nat.le_of_not_gt small) eq,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have packed := S.sub_mem (inside i) lower_mem
    rw [diff] at packed
    simpa [smul_smul, diag i] using S.smul_mem (row i i)⁻¹ packed

abbrev GroupWithTail (p d : ℕ) (A : Type*) := Multiplicative (ZMod (p^d)) × A

/-- Every nontrivial finite abelian p-group has a largest cyclic direct
factor whose order kills the complement. -/
theorem largest_cyclic_factor (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (A : Type) [CommGroup A] [Finite A] (ha : IsPGroup p A) (order : Nat.card A = p^k) :
    ∃ (d : ℕ) (T : CommGrpCat.{0}), 0 < d ∧ Finite T ∧ IsPGroup p T ∧
      p^d * Nat.card T = p^k ∧ (∀ x : T, x^(p^d) = 1) ∧
      Nonempty (A ≃* GroupWithTail p d T) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, e, sorted, ⟨v⟩⟩ := exists_ordered_row_product p A ha
  cases m with
  | zero =>
    have one : Nat.card (RowProduct p e) = 1 := by rw [RowProduct, Nat.card_pi]; simp
    have impossible := order.symm.trans ((Nat.card_congr v.toEquiv).trans one)
    exact False.elim ((Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt).ne' impossible)
  | succ m =>
    let d := e 0 + 1
    let T := RowProduct p (fun i : Fin m => e i.succ)
    let cut : RowProduct p e ≃* CyclicRow p (e 0) × T :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun x => Fin.cons x.1 x.2
        left_inv := fun x => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have cardZ : Nat.card (Multiplicative (ZMod (p^d))) = p^d := Nat.card_zmod _
    let z : CyclicRow p (e 0) ≃* Multiplicative (ZMod (p^d)) :=
      mulEquivOfCyclicCardEq ((Complex.card_rootsOfUnity _).trans
        ((pow_succ p (e 0)).symm.trans cardZ.symm))
    let w : A ≃* GroupWithTail p d T := v.trans (cut.trans (z.prodCongr (MulEquiv.refl T)))
    let projection := (MonoidHom.snd (Multiplicative (ZMod (p^d))) T).comp w.toMonoidHom
    have onto : Function.Surjective projection := by
      intro t
      exact ⟨w.symm (1,t), congrArg Prod.snd (w.apply_symm_apply (1,t))⟩
    refine ⟨d, CommGrpCat.of T, Nat.zero_lt_succ _, inferInstance,
      ha.of_surjective projection onto, ?_, ?_, ⟨w⟩⟩
    · change p^d * Nat.card T = p^k
      rw [← cardZ, ← Nat.card_prod]
      exact (Nat.card_congr w.toEquiv).symm.trans order
    · intro x
      apply funext
      intro i
      apply Subtype.ext
      have hle : e i.succ + 1 ≤ d := Nat.succ_le_succ (sorted (Fin.zero_le _))
      obtain ⟨c,hc⟩ := pow_dvd_pow p hle
      change ((x i : ℂˣ)^(p^d)) = 1
      have root : (x i : ℂˣ)^((p^(e i.succ))*p) = 1 := (x i).property
      rw [hc, pow_mul, show (x i : ℂˣ)^(p^(e i.succ+1)) = 1 by
        simpa only [pow_succ] using root, one_pow]

/-- Linear combinations of surjection counts to smaller targets whose
order times exponent is at most the given source order. -/
noncomputable def measurements {ι : Type*} (source : ι → Type) [∀ i, CommGroup (source i)]
    (p k : ℕ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {v | ∃ (T : Type) (_ : CommGroup T) (_ : Finite T),
    IsPGroup p T ∧ Nat.card T < p^k ∧
    (∃ u : ℕ, p^u * Nat.card T ≤ p^k ∧ ∀ x : T, x^(p^u) = 1) ∧
    v = fun i => (Nat.card {f : source i →* T // Function.Surjective f} : ℝ)}

local instance fixedOrderSubgroupEnumeration {B : Type*} [Group B] [Finite B] : Fintype (Subgroup B) :=
  Syxtek.CohenLenstra.finiteSubgroups

private theorem hom_measurement {ι : Type*} (source : ι → Type) [∀ i, CommGroup (source i)]
    [∀ i, Finite (source i)] (p k : ℕ) (B : Type) [CommGroup B] [Finite B]
    (hb : IsPGroup p B) (small : Nat.card B < p^k)
    (u : ℕ) (budget : p^u * Nat.card B ≤ p^k) (kill : ∀ x : B, x^(p^u) = 1) :
    (fun i => (Nat.card (source i →* B) : ℝ)) ∈ measurements source p k := by
  let mark (H : Subgroup B) (i : ι) : ℝ := Nat.card {f : source i →* H // Function.Surjective f}
  have entry (H : Subgroup B) : mark H ∈ measurements source p k := by
    apply Submodule.subset_span
    exact ⟨H, inferInstance, inferInstance, hb.to_subgroup H, H.card_le_card_group.trans_lt small,
      ⟨u, (Nat.mul_le_mul_left _ H.card_le_card_group).trans budget,
        fun x => Subtype.ext (kill x.val)⟩, rfl⟩
  have eq : (fun i => (Nat.card (source i →* B) : ℝ)) = ∑ H : Subgroup B, mark H := by
    funext i
    rw [card_homs_by_image]
    simp [mark, Finset.sum_apply]
  rw [eq]
  exact (measurements source p k).sum_mem fun H _ => entry H

private theorem adjusted_measurement {ι : Type*} (source : ι → Type) [∀ i, CommGroup (source i)]
    [∀ i, Finite (source i)] (p k : ℕ) (B : Type) [CommGroup B] [Finite B]
    (hb : IsPGroup p B) (small : Nat.card B < p^k)
    (u : ℕ) (budget : p^u * Nat.card B ≤ p^k) (kill : ∀ x : B, x^(p^u) = 1) :
    (fun i => (adjusted (source i) B : ℝ)) ∈ measurements source p k := by
  let S := measurements source p k
  have add_rows {α : Type} (s : Finset α) (f : α → ι → ℝ) (hf : ∀ a ∈ s, f a ∈ S) :
      (fun i => ∑ a ∈ s, f a i) ∈ S := by
    have eq : (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, f a := by
      ext i; simp [Finset.sum_apply]
    rw [eq]
    exact S.sum_mem hf
  simp only [adjusted, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply add_rows
  intro H _
  exact S.smul_mem _ (hom_measurement source p k H (hb.to_subgroup H)
    (H.card_le_card_group.trans_lt small) u ((Nat.mul_le_mul_left _ H.card_le_card_group).trans budget)
    (fun x => Subtype.ext (kill x.val)))

/-- For a family of distinct group types of fixed order, with each largest
cyclic factor displayed, proper quotient counts span every type indicator. -/
theorem fixed_order_indicators (p k : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι]
    (d : ι → ℕ) (T : ι → Type) [∀ i, CommGroup (T i)] [∀ i, Finite (T i)]
    (positive : ∀ i, 0 < d i) (order : ∀ i, p^(d i) * Nat.card (T i) = p^k)
    (primary : ∀ i, IsPGroup p (T i)) (kill : ∀ i (x : T i), x^(p^(d i)) = 1)
    (unique : ∀ i j, Nonempty (GroupWithTail p (d i) (T i) ≃*
      GroupWithTail p (d j) (T j)) → i = j) :
    ∀ i, indicator i ∈ measurements (fun j => GroupWithTail p (d j) (T j)) p k := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let A (i : ι) := GroupWithTail p (d i) (T i)
  let row (i j : ι) : ℝ := adjusted (A j) (T i)
  have inside (i : ι) : row i ∈ measurements A p k := by
    have long : 1 < p^(d i) := Nat.one_lt_pow (positive i).ne' (Fact.out : p.Prime).one_lt
    have pos : 0 < Nat.card (T i) := Nat.card_pos
    exact adjusted_measurement A p k (T i) (primary i) (by rw [← order i]; nlinarith)
      (d i) (order i).le (kill i)
  apply triangular_span _ d row inside
  · intro i
    change (↑(adjusted (GroupWithTail p (d i) (T i)) (T i)) : ℝ) ≠ 0
    rw [reads_tail_type _ _ _ (kill i) le_rfl, if_pos ⟨MulEquiv.refl _⟩]
    let : Finite (T i ≃* T i) :=
      Finite.of_injective (fun e : T i ≃* T i => (e : T i → T i)) DFunLike.coe_injective
    have pos₁ : 0 < Nat.card (T i) := Nat.card_pos
    have pos₂ : 0 < Nat.card (T i ≃* T i) := Nat.card_pos
    positivity
  · intro i j hle hne
    have ppos : 0 < p := (Fact.out : p.Prime).pos
    have len : p^(d i) ≤ p^(d j) := Nat.pow_le_pow_right ppos hle
    have cross : p^(d i) * Nat.card (T j) ≤ p^(d i) * Nat.card (T i) :=
      (Nat.mul_le_mul_right _ len).trans_eq ((order j).trans (order i).symm)
    have size := Nat.le_of_mul_le_mul_left cross (Nat.pow_pos ppos)
    have kills (x : T i) : x^(p^(d j)) = 1 := by
      obtain ⟨n, hn⟩ := pow_dvd_pow p hle
      rw [hn, pow_mul, kill i, one_pow]
    have different : ¬ Nonempty (T j ≃* T i) := by
      rintro ⟨e⟩
      have card := Nat.card_congr e.toEquiv
      have products := (order j).trans (order i).symm
      rw [card] at products
      have powers := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := T i)) products
      have lengths := congrArg (fun a : ℕ => a.factorization p) powers
      simp only [Nat.factorization_pow_self (Fact.out : p.Prime)] at lengths
      have left : Multiplicative (ZMod (p^(d j))) ≃* Multiplicative (ZMod (p^(d i))) := by
        rw [lengths]
      exact hne (unique j i ⟨left.prodCongr e⟩)
    change (↑(adjusted (GroupWithTail p (d j) (T j)) (T i)) : ℝ) = 0
    rw [reads_tail_type _ _ _ kills size, if_neg different, Int.cast_zero]

/-- All finite abelian p-groups of one order, including isomorphic copies. -/
structure OrderModel (p k : ℕ) where
  group : CommGrpCat.{0}
  finite : Finite group
  primary : IsPGroup p group
  order : Nat.card group = p^k

private abbrev ProfileCode (p k : ℕ) := Fin (k+1) → Fin (p^k+1)

private noncomputable def code {p k : ℕ} (M : OrderModel p k) : ProfileCode p k :=
  fun j => ⟨torsionProfile p M.group j, by
    let : Finite M.group := M.finite
    have bound : torsionProfile p M.group j ≤ Nat.card M.group :=
      (powMonoidHom (p^(j : ℕ)) : M.group →* M.group).ker.card_le_card_group
    rw [M.order] at bound
    omega⟩

private theorem code_eq_iff {p k : ℕ} [Fact p.Prime] (M N : OrderModel p k) :
    code M = code N ↔ Nonempty (M.group ≃* N.group) := by
  let : Finite M.group := M.finite
  let : Finite N.group := N.finite
  constructor
  · intro eq
    apply (HalfOrderTorsion.iso_iff_half_torsion p k M.group N.group M.primary N.primary
      M.order N.order).mpr
    intro j hj
    exact congrArg Fin.val (congrFun eq ⟨j, by omega⟩)
  · rintro ⟨e⟩
    funext j
    exact Fin.ext (torsion_profile_congr e p j)

private abbrev Realized (p k : ℕ) := {c : ProfileCode p k // ∃ M : OrderModel p k, code M = c}

private noncomputable def representative {p k : ℕ} (i : Realized p k) : OrderModel p k :=
  i.property.choose

private theorem represents {p k : ℕ} (i : Realized p k) : code (representative i) = i.val :=
  i.property.choose_spec

private noncomputable def index {p k : ℕ} (M : OrderModel p k) : Realized p k :=
  ⟨code M, M, rfl⟩

private theorem surjections_congr {U V T : Type*} [Group U] [Group V] [Group T] (e : U ≃* V) :
    Nat.card {f : U →* T // Function.Surjective f} =
      Nat.card {f : V →* T // Function.Surjective f} := by
  let h : (U →* T) ≃ (V →* T) :=
    { toFun := fun f => f.comp e.symm.toMonoidHom, invFun := fun f => f.comp e.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun x => by simp
      right_inv := fun f => MonoidHom.ext fun x => by simp }
  apply Nat.card_congr (Equiv.subtypeEquiv h (fun f => ?_))
  constructor
  · exact fun hf => hf.comp e.symm.surjective
  · intro hf t
    obtain ⟨y,hy⟩ := hf t
    exact ⟨e.symm y, hy⟩

/-- On *all* finite abelian p-groups of order p^k, the indicator of any
specified type lies in the span of the smaller, exponent-bounded tests. -/
theorem all_order_indicators (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (G : OrderModel p k) :
    (fun M : OrderModel p k => if Nonempty (M.group ≃* G.group) then (1 : ℝ) else 0) ∈
      measurements (fun M : OrderModel p k => (M.group : Type)) p k := by
  let : Fintype (Realized p k) := Fintype.ofFinite _
  have decomp (i : Realized p k) := by
    let M := representative i
    let : Finite M.group := M.finite
    exact largest_cyclic_factor p k hk M.group M.primary M.order
  choose d T positive finite primary order kill isos using decomp
  let (i : Realized p k) : Finite (T i) := finite i
  let A (i : Realized p k) := GroupWithTail p (d i) (T i)
  let e (i : Realized p k) : (representative i).group ≃* A i := (isos i).some
  have unique (i j : Realized p k) (v : Nonempty (A i ≃* A j)) : i = j := by
    obtain ⟨v⟩ := v
    apply Subtype.ext
    rw [← represents i, ← represents j]
    exact (code_eq_iff _ _).mpr ⟨(e i).trans (v.trans (e j).symm)⟩
  let allSource (M : OrderModel p k) : Type := M.group
  let S := measurements allSource p k
  let pull : (Realized p k → ℝ) →ₗ[ℝ] (OrderModel p k → ℝ) :=
    { toFun := fun f M => f (index M), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have preserve : measurements A p k ≤ S.comap pull := by
    apply Submodule.span_le.mpr
    rintro v ⟨B, comm, fin, primaryB, small, budget, rfl⟩
    change (fun M : OrderModel p k => (Nat.card {f : A (index M) →* B // Function.Surjective f} : ℝ)) ∈ S
    have eq (M : OrderModel p k) : Nonempty ((representative (index M)).group ≃* M.group) :=
      (code_eq_iff _ _).mp (represents (index M))
    have ident (M : OrderModel p k) := surjections_congr (T := B)
      ((e (index M)).symm.trans (eq M).some)
    simp_rw [ident]
    exact Submodule.subset_span ⟨B, comm, fin, primaryB, small, budget, rfl⟩
  have result := preserve (fixed_order_indicators p k d (fun i => (T i : Type))
    positive order primary kill unique (index G))
  change (fun M : OrderModel p k => indicator (index G) (index M)) ∈ S at result
  have same (M : OrderModel p k) : index M = index G ↔ Nonempty (M.group ≃* G.group) :=
    Subtype.ext_iff.trans (code_eq_iff M G)
  simpa only [indicator, same] using result

private structure Target (p k : ℕ) where
  group : CommGrpCat.{0}
  finite : Finite group
  primary : IsPGroup p group
  small : Nat.card group < p^k
  bound : ∃ u : ℕ, p^u * Nat.card group ≤ p^k ∧ ∀ x : group, x^(p^u) = 1

/-- One finite list of proper targets and real coefficients reads the chosen
Sylow type from surjections out of every finite abelian ambient group in
the order slice. Each target has order times exponent at most p^k. -/
theorem proper_quotient_interpolation (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (G : Type) [CommGroup G] [Finite G] (hg : IsPGroup p G) (orderG : Nat.card G = p^k) :
    ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (b : Fin n → ℕ) (a : Fin n → ℝ),
      (∀ i, Finite (B i) ∧ IsPGroup p (B i) ∧ Nat.card (B i) = p^(b i) ∧ b i < k ∧
        ∀ x : B i, x^(p^(k-b i)) = 1) ∧
      ∀ (A : CommGrpCat.{0}), Finite A → (Nat.card A).factorization p = k →
        (if ∃ P : Sylow p A, Nonempty (P ≃* G) then (1 : ℝ) else 0) =
          ∑ i, a i * (Nat.card {f : A →* B i // Function.Surjective f} : ℝ) := by
  let val (t : Target p k) (M : OrderModel p k) : ℝ :=
    Nat.card {f : M.group →* t.group // Function.Surjective f}
  have eqspan : measurements (fun M : OrderModel p k => (M.group : Type)) p k =
      Submodule.span ℝ (Set.range val) := by
    unfold measurements
    congr 1
    ext v
    constructor
    · rintro ⟨T, comm, fin, primary, small, bd, rfl⟩
      exact ⟨⟨CommGrpCat.of T, fin, primary, small, bd⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.group, inferInstance, t.finite, t.primary, t.small, t.bound, rfl⟩
  let modelG : OrderModel p k := ⟨CommGrpCat.of G, inferInstance, hg, orderG⟩
  have ordinary := all_order_indicators p k hk modelG
  rw [eqspan] at ordinary
  obtain ⟨coef,hcoef⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ordinary
  let J := ↥coef.support
  let n := Fintype.card J
  let pack : Fin n ≃ J := (Fintype.equivFin J).symm
  let pick (i : Fin n) : Target p k := (pack i).val
  let (i : Fin n) : Finite (pick i).group := (pick i).finite
  choose b hb using fun i : Fin n => (pick i).primary.exists_card_eq
  refine ⟨n, fun i => (pick i).group, b, fun i => coef (pick i), ?_, ?_⟩
  · intro i
    have small := (pick i).small
    rw [hb i] at small
    have blt : b i < k := by
      by_contra! h
      exact small.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)
    refine ⟨inferInstance, (pick i).primary, hb i, blt, ?_⟩
    obtain ⟨u,budget,kill⟩ := (pick i).bound
    rw [hb i, ← pow_add] at budget
    have length : u+b i ≤ k := by
      by_contra! h
      exact budget.not_gt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt h)
    obtain ⟨m,hm⟩ := pow_dvd_pow p (show u ≤ k-b i by omega)
    intro x
    rw [hm, pow_mul, kill, one_pow]
  · intro A finA hA
    let : Finite A := finA
    let P : Sylow p A := Classical.choice inferInstance
    let : Unique (Sylow p A) := P.unique_of_normal (by infer_instance)
    let M : OrderModel p k := ⟨CommGrpCat.of P, inferInstance, P.isPGroup',
      by rw [P.card_eq_multiplicity, hA]⟩
    have event : (∃ Q : Sylow p A, Nonempty (Q ≃* G)) ↔ Nonempty (M.group ≃* modelG.group) := by
      constructor
      · rintro ⟨Q,e⟩
        rwa [Subsingleton.elim Q P] at e
      · exact fun e => ⟨P,e⟩
    have same : @ite ℝ (∃ Q : Sylow p A, Nonempty (Q ≃* G)) (Classical.propDecidable _) 1 0 =
        (if Nonempty (M.group ≃* modelG.group) then (1 : ℝ) else 0) := by
      by_cases h : ∃ Q : Sylow p A, Nonempty (Q ≃* G)
      · rw [if_pos h, if_pos (event.mp h)]
      · rw [if_neg h, if_neg (fun g => h (event.mpr g))]
    calc
      _ = (if Nonempty (M.group ≃* modelG.group) then (1 : ℝ) else 0) := same
      _ = (coef.sum fun t c => c • val t) M := (congrFun hcoef M).symm
      _ = ∑ t ∈ coef.support, coef t * val t M := by
        simp [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ j : J, coef j.val * val j.val M := (coef.support.sum_coe_sort _).symm
      _ = ∑ i : Fin n, coef (pick i) * val (pick i) M :=
        (pack.sum_comp (fun j : J => coef j.val * val j.val M)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [val, M, ← card_surjections_sylow p P (pick i).primary]

end Syxtek.CohenLenstra.FixedOrderInterpolation

namespace Syxtek.CohenLenstra.IndexedLatticeFlags

open scoped BigOperators

abbrev Epi (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

abbrev AtIndex (F : Type*) [Group F] (d : ℕ) := {L : Subgroup F // L.index = d}

/-- A quotient epimorphism is the same as an epimorphism killing the subgroup. -/
def descend {F B : Type*} [CommGroup F] [Group B] (L : Subgroup F) :
    Epi (F ⧸ L) B ≃ {f : Epi F B // L ≤ f.val.ker} where
  toFun f := ⟨⟨f.val.comp (QuotientGroup.mk' L),
    f.property.comp (QuotientGroup.mk'_surjective L)⟩, by
      intro x hx
      change f.val (x : F ⧸ L) = 1
      rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]⟩
  invFun f := ⟨QuotientGroup.lift L f.val.val f.property, by
    intro b
    obtain ⟨x,hx⟩ := f.val.property b
    exact ⟨(x : F ⧸ L), hx⟩⟩
  left_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L y
    rfl
  right_inv _ := rfl

/-- A subgroup of ambient index d times the kernel index, contained in that
kernel, is a subgroup of relative index d in the kernel. -/
def kernel_subgroups {F B : Type*} [CommGroup F] [Group B] [Finite B]
    (f : Epi F B) (d : ℕ) :
    {L : Subgroup F // L.index = d * Nat.card B ∧ L ≤ f.val.ker} ≃ AtIndex f.val.ker d := by
  have idx : f.val.ker.index = Nat.card B :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f.val f.property).toEquiv
  refine
    { toFun := fun L => ⟨L.val.subgroupOf f.val.ker, ?_⟩
      invFun := fun K => ⟨K.val.map f.val.ker.subtype, ?_, Subgroup.map_subtype_le _⟩
      left_inv := fun L => Subtype.ext (Subgroup.map_subgroupOf_eq_of_le L.property.2)
      right_inv := fun K => Subtype.ext (Subgroup.comap_map_eq_self_of_injective
        f.val.ker.subtype_injective K.val) }
  · have mul := Subgroup.relIndex_mul_index L.property.2
    rw [idx, L.property.1] at mul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos mul
  · rw [Subgroup.index_map_subtype, K.property, idx]

/-- Count flags in either order. Choose the smaller sublattice first, or
choose an epimorphism onto B and then a subgroup of its kernel. -/
def indexed_flags (F B : Type*) [CommGroup F] [Group B] [Finite B] (d : ℕ) :
    (Σ L : AtIndex F (d * Nat.card B), Epi (F ⧸ L.val) B) ≃
      (Σ f : Epi F B, AtIndex f.val.ker d) := by
  let swap : (Σ L : AtIndex F (d * Nat.card B), {f : Epi F B // L.val ≤ f.val.ker}) ≃
      (Σ f : Epi F B, {L : Subgroup F // L.index = d * Nat.card B ∧ L ≤ f.val.ker}) :=
    { toFun := fun ⟨L,f⟩ => ⟨f.val, L.val, L.property, f.property⟩
      invFun := fun ⟨f,L⟩ => ⟨⟨L.val,L.property.1⟩, f,L.property.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let first := Equiv.sigmaCongrRight (fun L : AtIndex F (d * Nat.card B) =>
    descend (B := B) L.val)
  let last := Equiv.sigmaCongrRight (fun f : Epi F B => kernel_subgroups f d)
  exact first.trans (swap.trans last)

/-- Isomorphic groups have equivalent sets of subgroups of each given index. -/
def transport_index {F K : Type*} [Group F] [Group K] (e : F ≃* K) (d : ℕ) :
    AtIndex F d ≃ AtIndex K d :=
  Equiv.subtypeEquiv e.mapSubgroup.toEquiv fun L => by
    change L.index = d ↔ (L.map e.toMonoidHom).index = d
    rw [show (L.map e.toMonoidHom).index = L.index from L.index_map_equiv e]

/-- When the epimorphism kernels are isomorphic to the ambient group,
the flag count is a product of two independent finite cardinalities. -/
theorem count_flags (F B : Type*) [CommGroup F] [Group B] [Finite B] (d : ℕ)
    (kernels : ∀ f : Epi F B, Nonempty (f.val.ker ≃* F)) :
    Nat.card (Σ L : AtIndex F (d * Nat.card B), Epi (F ⧸ L.val) B) =
      Nat.card (Epi F B) * Nat.card (AtIndex F d) := by
  classical
  let eq := (indexed_flags F B d).trans
    ((Equiv.sigmaCongrRight fun f : Epi F B => transport_index (kernels f).some d).trans
      (Equiv.sigmaEquivProd _ _))
  exact (Nat.card_congr eq).trans (Nat.card_prod _ _)

/-- Every surjection from a free integer lattice to a finite abelian group
has a kernel isomorphic to the lattice itself, also in dimension zero. -/
theorem free_lattice_kernel (n : ℕ) (B : Type*) [CommGroup B] [Finite B]
    (f : Epi (Multiplicative (Fin n → ℤ)) B) :
    Nonempty (f.val.ker ≃* Multiplicative (Fin n → ℤ)) := by
  let V := Fin n → ℤ
  let : Finite (Additive B) := (inferInstance : Finite B)
  let g : V →+ Additive B := f.val.toAdditive
  let N : Submodule ℤ V := g.ker.toIntSubmodule
  have qfinite : Finite (V ⧸ N) := by
    change Finite (V ⧸ g.ker)
    exact Finite.of_injective _ (QuotientAddGroup.quotientKerEquivOfSurjective g f.property).injective
  have full := (Submodule.finiteQuotient_iff N).mp qfinite
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq full
  let same : f.val.ker ≃* Multiplicative N :=
    { toFun := fun x => Multiplicative.ofAdd ⟨x.val.toAdd, x.property⟩
      invFun := fun x => ⟨Multiplicative.ofAdd x.toAdd.val, x.toAdd.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  exact ⟨same.trans e.toAddEquiv.toMultiplicative⟩

/-- The integer-lattice double count at every relative index and finite target. -/
theorem integer_lattice_flags (n d : ℕ) (B : Type*) [CommGroup B] [Finite B] :
    Nat.card (Σ L : AtIndex (Multiplicative (Fin n → ℤ)) (d * Nat.card B),
      Epi (Multiplicative (Fin n → ℤ) ⧸ L.val) B) =
      Nat.card (Epi (Multiplicative (Fin n → ℤ)) B) *
        Nat.card (AtIndex (Multiplicative (Fin n → ℤ)) d) :=
  count_flags _ B d (free_lattice_kernel n B)

end Syxtek.CohenLenstra.IndexedLatticeFlags

namespace Syxtek.CohenLenstra.LatticeCyclicNormalization

open IndexedLatticeFlags
open scoped BigOperators Classical

/-- At fixed p-power order, every positive cyclic layer together counts
all nontrivial characters of the finite abelian group. -/
theorem cyclic_layers (p k : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] [Finite A]
    (orderA : Nat.card A = p^k) :
    1 + ∑ j ∈ Finset.range k, Nat.card (Epi A (rootsOfUnity (p^(j+1)) ℂ)) = p^k := by
  let layer (j : ℕ) := (powMonoidHom (p^j) : A →* A).ker
  have increasing (j : ℕ) : layer j ≤ layer (j+1) := by
    intro x hx
    change x^(p^(j+1)) = 1
    rw [pow_succ, pow_mul, show x^(p^j) = 1 from hx, one_pow]
  have sum (v : ℕ) :
      1 + ∑ j ∈ Finset.range v, Nat.card (Epi A (rootsOfUnity (p^(j+1)) ℂ)) =
        Nat.card (layer v) := by
    induction v with
    | zero =>
      have first : layer 0 = ⊥ := by ext x; simp [layer, MonoidHom.mem_ker]
      simp [first]
    | succ v ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ih, Epi, card_surjections_cyclic_prime_power]
      have bound := Subgroup.card_le_of_le (increasing v)
      change Nat.card (layer v) + (Nat.card (layer (v+1)) - Nat.card (layer v)) =
        Nat.card (layer (v+1))
      omega
  have last : layer k = ⊤ := by
    apply top_unique
    intro x _
    change x^(p^k) = 1
    rw [← orderA, pow_card_eq_one']
  rw [sum, last, ← orderA]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- For a finitely generated abelian group there are finitely many
subgroups of each positive index. -/
theorem finite_at_index (F : Type*) [CommGroup F] [Group.FG F] (d : ℕ) (hd : d ≠ 0) :
    Finite (AtIndex F d) := by
  let K := (powMonoidHom d : F →* F).range
  let : K.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg F hd
  let : Finite (Subgroup (F ⧸ K)) :=
    Finite.of_injective (fun H : Subgroup (F ⧸ K) => (H : Set (F ⧸ K))) SetLike.coe_injective
  let q := QuotientGroup.mk' K
  have below (L : AtIndex F d) : q.ker ≤ L.val := by
    rw [QuotientGroup.ker_mk']
    rintro _ ⟨x,rfl⟩
    change x^d ∈ L.val
    simpa only [L.property] using L.val.pow_index_mem x
  have recover (L : AtIndex F d) : (L.val.map q).comap q = L.val := by
    rw [Subgroup.comap_map_eq, sup_eq_left.mpr (below L)]
  apply Finite.of_injective (fun L : AtIndex F d => L.val.map q)
  intro L M same
  exact Subtype.ext ((recover L).symm.trans ((congrArg (Subgroup.comap q) same).trans (recover M)))

/-- A homomorphism out of the free lattice is a tuple of arbitrary images. -/
noncomputable def lattice_homs (n : ℕ) (B : Type*) [CommGroup B] :
    (Multiplicative (Fin n → ℤ) →* B) ≃ (Fin n → B) := by
  let V := Fin n → ℤ
  let lin : (Multiplicative V →* B) ≃ (V →ₗ[ℤ] Additive B) :=
    { toFun := fun f => f.toAdditive.toIntLinearMap
      invFun := fun g => g.toAddMonoidHom.toMultiplicative
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact lin.trans ((Pi.basisFun ℤ (Fin n)).constr ℤ (M' := Additive B)).toEquiv.symm

/-- The tuple records the actual images of the integer basis vectors. -/
theorem lattice_homs_apply (n : ℕ) (B : Type*) [CommGroup B]
    (f : Multiplicative (Fin n → ℤ) →* B) (i : Fin n) :
    lattice_homs n B f i = f (Multiplicative.ofAdd (Pi.basisFun ℤ (Fin n) i)) := rfl

private abbrev FreeLattice (n : ℕ) := Multiplicative (Fin n → ℤ)

private theorem finite_homs (n : ℕ) (B : Type*) [CommGroup B] [Finite B] :
    Finite (FreeLattice n →* B) :=
  Finite.of_equiv (Fin n → B) (lattice_homs n B).symm

/-- A nonsurjective tuple of basis images omits some element of the target.
Counting all possible omitted elements bounds the number of such maps. -/
theorem missed_image_bound (n : ℕ) (B : Type*) [CommGroup B] [Finite B] :
    Nat.card {f : FreeLattice n →* B // ¬ Function.Surjective f} ≤
      Nat.card B * (Nat.card B-1)^n := by
  classical
  let : Fintype B := Fintype.ofFinite _
  let bad := {f : FreeLattice n →* B // ¬ Function.Surjective f}
  have omitted (f : bad) : ∃ b : B, ∀ x, f.val x ≠ b := by
    by_contra! h
    exact f.property h
  let encode (f : bad) : Σ b : B, Fin n → {x : B // x ≠ b} :=
    ⟨(omitted f).choose, fun i => ⟨lattice_homs n B f.val i,
      (omitted f).choose_spec (Multiplicative.ofAdd (Pi.basisFun ℤ (Fin n) i))⟩⟩
  have one_to_one : Function.Injective encode := by
    intro f g eq
    apply Subtype.ext
    apply (lattice_homs n B).injective
    exact congrArg (fun t : Σ b : B, Fin n → {x : B // x ≠ b} => fun i => (t.snd i).val) eq
  have remove (b : B) : Nat.card {x : B // x ≠ b} = Nat.card B-1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  calc
    _ ≤ Nat.card (Σ b : B, Fin n → {x : B // x ≠ b}) := Nat.card_le_card_of_injective encode one_to_one
    _ = _ := by
      rw [Nat.card_sigma]
      simp only [Nat.card_fun, Nat.card_fin, remove, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card (α := B), Nat.cast_id]

/-- For a fixed finite abelian target, the fraction of epimorphisms
among all maps from the free rank-n lattice tends to one. -/
theorem generating_limit (B : Type*) [CommGroup B] [Finite B] :
    Filter.Tendsto (fun n : ℕ => (Nat.card (Epi (FreeLattice n) B) : ℝ) / (Nat.card B : ℝ)^n)
      Filter.atTop (nhds 1) := by
  classical
  let m := Nat.card B
  have mp : 0 < m := Nat.card_pos
  have mreal : 0 < (m : ℝ) := by exact_mod_cast mp
  let bad (n : ℕ) := Nat.card {f : FreeLattice n →* B // ¬ Function.Surjective f}
  have total (n : ℕ) : Nat.card (Epi (FreeLattice n) B) + bad n = m^n := by
    let : Finite (FreeLattice n →* B) := finite_homs n B
    let : Fintype (FreeLattice n →* B) := Fintype.ofFinite _
    have allmaps : Nat.card (FreeLattice n →* B) = m^n := by
      rw [Nat.card_congr (lattice_homs n B), Nat.card_fun, Nat.card_fin]
    rw [← allmaps]
    simp only [Epi, bad, Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl]
    have le := Fintype.card_subtype_le (fun f : FreeLattice n →* B => Function.Surjective f)
    omega
  let q : ℝ := ((m-1 : ℕ) : ℝ) / m
  have low : 0 ≤ q := by dsimp [q]; positivity
  have small : q < 1 := by
    dsimp [q]
    apply (div_lt_one mreal).mpr
    exact_mod_cast (show m-1 < m by omega)
  have power := (tendsto_pow_atTop_nhds_zero_of_lt_one low small).const_mul (m : ℝ)
  have zero : Filter.Tendsto (fun n : ℕ => (bad n : ℝ)/(m : ℝ)^n) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun _ => by positivity) (fun n => ?_) (by simpa using power)
    have le : (bad n : ℝ) ≤ m * ((m-1 : ℕ) : ℝ)^n := by exact_mod_cast missed_image_bound n B
    dsimp [q]
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right le (pow_nonneg mreal.le _)
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub zero
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards with n
  have t : (Nat.card (Epi (FreeLattice n) B) : ℝ) + (bad n : ℝ) = (m : ℝ)^n := by
    exact_mod_cast total n
  change 1 - (bad n : ℝ)/(m : ℝ)^n = (Nat.card (Epi (FreeLattice n) B) : ℝ)/(m : ℝ)^n
  field_simp
  linarith

/-- The number of rank-n integer sublattices of index p^k. -/
noncomputable def latticeCount (n p k : ℕ) := Nat.card (AtIndex (FreeLattice n) (p^k))

private theorem finite_lattice_quotient (n : ℕ) {d : ℕ} (hd : d ≠ 0)
    (L : AtIndex (FreeLattice n) d) : Finite (FreeLattice n ⧸ L.val) :=
  (Nat.card_ne_zero.mp (show Nat.card (FreeLattice n ⧸ L.val) ≠ 0 from
    (show Nat.card (FreeLattice n ⧸ L.val) = d from L.property).symm ▸ hd)).2

/-- The cyclic quotient count gives a recursion in the index exponent
for each fixed lattice dimension. -/
theorem count_cyclic_flags (p n k : ℕ) [Fact p.Prime] :
    latticeCount n p k + ∑ j ∈ Finset.range k,
      Nat.card (Epi (FreeLattice n) (rootsOfUnity (p^(j+1)) ℂ)) * latticeCount n p (k-(j+1)) =
        p^k * latticeCount n p k := by
  classical
  let F := FreeLattice n
  let I := AtIndex F (p^k)
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fintype I := @Fintype.ofFinite _ (finite_at_index F _ (pow_ne_zero _ hp.ne_zero))
  let Q (L : I) := F ⧸ L.val
  let (L : I) : Finite (Q L) := finite_lattice_quotient n (pow_ne_zero _ hp.ne_zero) L
  let C (j : ℕ) := rootsOfUnity (p^(j+1)) ℂ
  let entry (L : I) (j : ℕ) := Nat.card (Epi (Q L) (C j))
  have by_group (L : I) : 1 + ∑ j ∈ Finset.range k, entry L j = p^k :=
    cyclic_layers p k (Q L) L.property
  have by_target (j : ℕ) (hj : j ∈ Finset.range k) :
      ∑ L : I, entry L j = Nat.card (Epi F (C j)) * latticeCount n p (k-(j+1)) := by
    have h := integer_lattice_flags n (p^(k-(j+1))) (C j)
    have target_card : Nat.card (C j) = p^(j+1) := Complex.card_rootsOfUnity _
    have exps : k-(j+1)+(j+1) = k := by have := Finset.mem_range.mp hj; omega
    rw [target_card, ← pow_add, exps] at h
    let (L : I) : Finite (Q L →* C j) :=
      Finite.of_injective (fun f : Q L →* C j => (f : Q L → C j)) DFunLike.coe_injective
    change Nat.card (Σ L : I, Epi (Q L) (C j)) = _ at h
    rwa [Nat.card_sigma] at h
  rw [← Finset.sum_congr rfl by_target, Finset.sum_comm]
  have count : latticeCount n p k = Fintype.card I := Nat.card_eq_fintype_card
  calc
    _ = ∑ L : I, (1 + ∑ j ∈ Finset.range k, entry L j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, count, Nat.cast_id]
    _ = _ := by simp [by_group, count, Nat.mul_comm]

/-- The reciprocal of the scale in the registered proper-quotient reduction. -/
noncomputable def modelMass (p k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, ((p : ℝ)-((p : ℝ)⁻¹)^i))⁻¹

private theorem factor_pos (p k : ℕ) [Fact p.Prime] : 0 < (p : ℝ)-((p : ℝ)⁻¹)^k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : ((p : ℝ)⁻¹)^k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp.le)
  linarith

private theorem mass_sum (p k : ℕ) [Fact p.Prime] :
    (∑ j ∈ Finset.range (k+1), modelMass p j) = (p : ℝ)^k * modelMass p k := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction k with
  | zero => simp [modelMass]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have factor : (p : ℝ)^(k+1)-1 = (p : ℝ)^k*((p : ℝ)-(p : ℝ)⁻¹^k) := by
      rw [pow_succ, mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
    have adj : ((p : ℝ)^(k+1)-1)*modelMass p (k+1) = (p : ℝ)^k * modelMass p k := by
      unfold modelMass
      rw [factor, Finset.prod_range_succ, mul_inv_rev, mul_assoc, ← mul_assoc
        ((p : ℝ)-(p : ℝ)⁻¹^k), mul_inv_cancel₀ (factor_pos p k).ne', one_mul]
    linarith

/-- The normalized index count of the free integer lattice. -/
noncomputable def density (n p k : ℕ) : ℝ :=
  (latticeCount n p k : ℝ) / ((p : ℝ)^k)^n

private theorem count_zero (n p : ℕ) : latticeCount n p 0 = 1 := by
  unfold latticeCount
  rw [pow_zero]
  let : Unique (AtIndex (FreeLattice n) 1) :=
    { default := ⟨⊤, Subgroup.index_top⟩
      uniq := fun L => Subtype.ext (Subgroup.index_eq_one.mp L.property) }
  exact Nat.card_unique

private theorem normalized_recursion (p n k : ℕ) [Fact p.Prime] :
    (∑ j ∈ Finset.range k,
      ((Nat.card (Epi (FreeLattice n) (rootsOfUnity (p^(j+1)) ℂ)) : ℝ) /
        ((p : ℝ)^(j+1))^n) * density n p (k-(j+1))) =
      ((p : ℝ)^k-1)*density n p k := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let Y (j : ℕ) : ℝ := Nat.card (Epi (FreeLattice n) (rootsOfUnity (p^(j+1)) ℂ))
  let Z (j : ℕ) : ℝ := latticeCount n p j
  have counts : Z k + ∑ j ∈ Finset.range k, Y j * Z (k-(j+1)) = (p : ℝ)^k * Z k := by
    dsimp only [Y, Z]
    exact_mod_cast count_cyclic_flags p n k
  calc
    _ = ∑ j ∈ Finset.range k, (Y j * Z (k-(j+1))) / ((p : ℝ)^k)^n := by
      apply Finset.sum_congr rfl
      intro j hj
      have add : j+1+(k-(j+1)) = k := by have := Finset.mem_range.mp hj; omega
      rw [density, div_mul_div_comm, ← mul_pow, ← pow_add, add]
    _ = _ := by
      rw [← Finset.sum_div]
      change _ = ((p : ℝ)^k-1) * (Z k / ((p : ℝ)^k)^n)
      rw [← mul_div_assoc]
      congr 1
      linarith

/-- As the lattice dimension increases, the normalized number of index-p^k
sublattices tends to the exact reciprocal scale for every prime and order. -/
theorem lattice_order_limit (p k : ℕ) [Fact p.Prime] :
    Filter.Tendsto (fun n : ℕ => density n p k) Filter.atTop (nhds (modelMass p k)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [density, count_zero, modelMass]
    | succ k =>
      let C (j : ℕ) := rootsOfUnity (p^(j+1)) ℂ
      have each (j : ℕ) (hj : j ∈ Finset.range (k+1)) := by
        have lower : k+1-(j+1) < k+1 := by omega
        have base := (generating_limit (C j)).mul (ih _ lower)
        have card : Nat.card (C j) = p^(j+1) := Complex.card_rootsOfUnity _
        simp only [card, Nat.cast_pow, one_mul] at base
        exact base
      have sums := tendsto_finsetSum (Finset.range (k+1)) each
      have pos : (p : ℝ)^(k+1)-1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero k)).ne'
      have weight : (∑ j ∈ Finset.range (k+1), modelMass p (k+1-(j+1))) =
          ((p : ℝ)^(k+1)-1)*modelMass p (k+1) := by
        have rev := Finset.sum_range_reflect (modelMass p) (k+1)
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at rev ⊢
        rw [rev]
        have next := mass_sum p (k+1)
        rw [Finset.sum_range_succ] at next
        linarith
      have lim := sums.div_const ((p : ℝ)^(k+1)-1)
      rw [weight, mul_div_cancel_left₀ _ pos] at lim
      apply lim.congr'
      filter_upwards with n
      rw [normalized_recursion, mul_div_cancel_left₀ _ pos]

abbrev QuotientSlice (n p k : ℕ) := AtIndex (Multiplicative (Fin n → ℤ)) (p^k)

abbrev LatticeQuotient {n p k : ℕ} (L : QuotientSlice n p k) :=
  Multiplicative (Fin n → ℤ) ⧸ L.val

theorem finite_quotient {n p k : ℕ} [Fact p.Prime] (L : QuotientSlice n p k) :
    Finite (LatticeQuotient L) :=
  finite_lattice_quotient n (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) L

noncomputable abbrev sliceFintype (n p k : ℕ) [Fact p.Prime] : Fintype (QuotientSlice n p k) :=
  @Fintype.ofFinite _ (finite_at_index _ _ (pow_ne_zero k (Fact.out : p.Prime).ne_zero))

/-- A normalized sum on index-p^k lattices, for an arbitrary real measurement. -/
noncomputable def average (n p k : ℕ) [Fact p.Prime] (f : QuotientSlice n p k → ℝ) : ℝ :=
  letI := sliceFintype n p k
  (∑ L, f L) / ((p : ℝ)^k)^n

/-- Every target B has the fixed-order Hall moment, obtained from a genuine
finite lattice count followed by a limit in the ambient dimension. -/
theorem lattice_quotient_moment (p k b : ℕ) [Fact p.Prime] (B : Type*) [CommGroup B] [Finite B]
    (orderB : Nat.card B = p^b) (small : b ≤ k) :
    Filter.Tendsto (fun n : ℕ => average n p k (fun L => (Nat.card (Epi (LatticeQuotient L) B) : ℝ)))
      Filter.atTop (nhds (modelMass p (k-b))) := by
  have lim := (generating_limit B).mul (lattice_order_limit p (k-b))
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards with n
  let : Fintype (QuotientSlice n p k) := sliceFintype n p k
  let (L : QuotientSlice n p k) : Finite (LatticeQuotient L) := finite_quotient L
  let (L : QuotientSlice n p k) : Finite (LatticeQuotient L →* B) :=
    Finite.of_injective (fun f : LatticeQuotient L →* B => (f : LatticeQuotient L → B))
      DFunLike.coe_injective
  have h := integer_lattice_flags n (p^(k-b)) B
  have add : k-b+b=k := by omega
  rw [orderB, ← pow_add, add] at h
  change Nat.card (Σ L : QuotientSlice n p k, Epi (LatticeQuotient L) B) = _ at h
  rw [Nat.card_sigma] at h
  change _ * density n p (k-b) = average n p k _
  rw [density, average, div_mul_div_comm, orderB, Nat.cast_pow, ← mul_pow, ← pow_add,
    show b+(k-b) = k by omega]
  congr 1
  exact_mod_cast h.symm

end Syxtek.CohenLenstra.LatticeCyclicNormalization

namespace Syxtek.CohenLenstra.NormalizedInterpolation

open IndexedLatticeFlags LatticeCyclicNormalization
open scoped BigOperators Classical

private theorem labelled_copies (A G : Type) [CommGroup A] [Finite A] [CommGroup G] [Finite G]
    (size : Nat.card A = Nat.card G) :
    (Nat.card (Epi A G) : ℝ) = (Nat.card (G ≃* G) : ℝ) *
      (if Nonempty (A ≃* G) then 1 else 0) := by
  let toIso : Epi A G ≃ (A ≃* G) :=
    { toFun := fun f => MulEquiv.ofBijective f.val (f.property.bijective_of_nat_card_le size.le)
      invFun := fun f => ⟨f.toMonoidHom, f.surjective⟩
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => MulEquiv.ext fun _ => rfl }
  rw [Nat.card_congr toIso]
  split_ifs with h
  · obtain ⟨e⟩ := h
    let eqv : (A ≃* G) ≃ (G ≃* G) :=
      { toFun := fun f => e.symm.trans f, invFun := fun f => e.trans f
        left_inv := fun f => MulEquiv.ext fun x => by simp
        right_inv := fun f => MulEquiv.ext fun x => by simp }
    rw [Nat.card_congr eqv, mul_one]
  · let : IsEmpty (A ≃* G) := ⟨fun e => h ⟨e⟩⟩
    simp [Nat.card_of_isEmpty]

private theorem maps_read_sylow (p k : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (orderG : Nat.card G = p^k)
    (A : CommGrpCat.{0}) [Finite A] (valuation : (Nat.card A).factorization p = k) :
    (Nat.card (Epi A G) : ℝ) = (Nat.card (G ≃* G) : ℝ) *
      (if ∃ P : Sylow p A, Nonempty (P ≃* G) then 1 else 0) := by
  let P : Sylow p A := Classical.choice inferInstance
  let : Unique (Sylow p A) := P.unique_of_normal (by infer_instance)
  have cardP : Nat.card P = Nat.card G := by rw [P.card_eq_multiplicity, valuation, orderG]
  have eq : (∃ Q : Sylow p A, Nonempty (Q ≃* G)) ↔ Nonempty (P ≃* G) := by
    constructor
    · rintro ⟨Q,h⟩
      rwa [Subsingleton.elim Q P] at h
    · exact fun h => ⟨P,h⟩
  have restriction := card_surjections_sylow p P hg
  change Nat.card (Epi A G) = Nat.card (Epi P G) at restriction
  rw [restriction, labelled_copies P G cardP]
  by_cases h : Nonempty (P ≃* G)
  · rw [if_pos h, if_pos (eq.mpr h)]
  · rw [if_neg h, if_neg (fun x => h (eq.mp x))]

/-- The full finite interpolation and model-normalization hypothesis of the
proper-quotient reduction, valid at every positive order and every prime. -/
theorem normalized_interpolation (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (G : Type) [CommGroup G] [Finite G] (hg : IsPGroup p G) (orderG : Nat.card G = p^k) :
    let scale (j : ℕ) : ℝ := ∏ t ∈ Finset.range j, ((p : ℝ)-((p : ℝ)⁻¹)^t)
    ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (b : Fin n → ℕ) (a : Fin n → ℝ),
      (∀ i, Finite (B i) ∧ IsPGroup p (B i) ∧ Nat.card (B i) = p^(b i) ∧ b i < k) ∧
      (∑ i, a i*(scale k/scale (k-b i))) = scale k/Nat.card (G ≃* G) ∧
      ∀ (A : CommGrpCat.{0}), Finite A → (Nat.card A).factorization p = k →
        (if ∃ P : Sylow p A, Nonempty (P ≃* G) then (1 : ℝ) else 0) =
          ∑ i, a i * (Nat.card (Epi A (B i)) : ℝ) := by
  dsimp only
  obtain ⟨m,B,b,a,targets,tests⟩ :=
    FixedOrderInterpolation.proper_quotient_interpolation p k hk G hg orderG
  refine ⟨m,B,b,a,fun i => ⟨(targets i).1,(targets i).2.1,(targets i).2.2.1,(targets i).2.2.2.1⟩,
    ?_,tests⟩
  let (i : Fin m) : Finite (B i) := (targets i).1
  let u : ℝ := Nat.card (G ≃* G)
  let : Finite (G ≃* G) :=
    Finite.of_injective (fun e : G ≃* G => (e : G → G)) DFunLike.coe_injective
  have up : 0 < u := by
    dsimp only [u]
    exact_mod_cast (Nat.card_pos (α := G ≃* G))
  let read (T : Type) [CommGroup T] (n : ℕ) (L : QuotientSlice n p k) : ℝ :=
    Nat.card (Epi (LatticeQuotient L) T)
  have linear (n : ℕ) : average n p k (read G n) =
      ∑ i, (u*a i)*average n p k (read (B i) n) := by
    let : Fintype (QuotientSlice n p k) := sliceFintype n p k
    have row (L : QuotientSlice n p k) : read G n L =
        ∑ i, (u*a i)*read (B i) n L := by
      let A := CommGrpCat.of (LatticeQuotient L)
      let : Finite A := finite_quotient L
      have order : Nat.card A = p^k := L.property
      have v : (Nat.card A).factorization p = k := by
        rw [order, Nat.factorization_pow_self (Fact.out : p.Prime)]
      have identity := maps_read_sylow p k G hg orderG A v
      rw [tests A inferInstance v, Finset.mul_sum] at identity
      simpa only [read, u, mul_assoc] using identity
    unfold average
    simp_rw [row]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, mul_div_assoc]
  have predict (i : Fin m) := lattice_quotient_moment p k (b i) (B i)
    (targets i).2.2.1 (targets i).2.2.2.1.le
  have lim := tendsto_finsetSum Finset.univ fun i _ => (predict i).const_mul (u*a i)
  have evaluated := lim.congr' (Filter.Eventually.of_forall fun n => (linear n).symm)
  have target := lattice_quotient_moment p k k G orderG le_rfl
  have eq := tendsto_nhds_unique target evaluated
  have base : modelMass p (k-k) = 1 := by simp [modelMass]
  rw [base] at eq
  have total : (∑ i, a i * modelMass p (k-b i)) = 1/u := by
    apply (eq_div_iff up.ne').mpr
    rw [mul_comm, Finset.mul_sum]
    simpa only [mul_assoc] using eq.symm
  let scale (j : ℕ) : ℝ := ∏ t ∈ Finset.range j, ((p : ℝ)-((p : ℝ)⁻¹)^t)
  change (∑ i, a i * (scale k / scale (k-b i))) = scale k/u
  calc
    _ = scale k * (∑ i, a i * modelMass p (k-b i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change a i * (scale k / scale (k-b i)) = scale k * (a i * (scale (k-b i))⁻¹)
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [total]; ring

end Syxtek.CohenLenstra.NormalizedInterpolation

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H2_R1.H2 := by
  intro p inst hp G comm fin hg k order hk
  exact Syxtek.CohenLenstra.NormalizedInterpolation.normalized_interpolation p k (by omega) G hg order
