import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1
import Mathlib

/-! # Counting ordinary quotients one cyclic coordinate at a time

I prove the finite-group hypothesis for the signed coordinate reduction.
The count uses finite abelian duality and the classification of finite
abelian groups. Credit to the Mathlib contributors, including Michael
Stoll for the character theory. Syxtek (@Atlascassiel), with Codex.
-/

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

def rootPower (m n : ℕ) : rootsOfUnity (m*n) ℂ →* rootsOfUnity n ℂ where
  toFun z := ⟨z.val^m, by
    change (z.val^m)^n = 1
    rw [← pow_mul]
    exact z.property⟩
  map_one' := Subtype.ext (one_pow m)
  map_mul' a b := Subtype.ext (mul_pow a.val b.val m)

theorem character_lifts_iff {A : Type*} [CommGroup A] [Finite A]
    (m n : ℕ) (χ : A →* rootsOfUnity n ℂ) :
    (∃ ψ : A →* rootsOfUnity (m*n) ℂ, (rootPower m n).comp ψ = χ) ↔
      ∀ a : A, a^m = 1 → χ a = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩ a ha
    apply Subtype.ext
    let u := (rootsOfUnity (m*n) ℂ).subtype.comp ψ
    change (u a)^m = 1
    rw [← map_pow, ha, map_one]
  · intro hχ
    let f := (rootsOfUnity n ℂ).subtype.comp χ
    let h : A →* A := powMonoidHom m
    have hk : h.ker ≤ f.ker := by
      intro a ha
      change (χ a : ℂˣ) = 1
      exact congrArg Subtype.val (hχ a ha)
    let e := QuotientGroup.quotientKerEquivRange h
    let u := QuotientGroup.lift h.ker f hk
    let v : h.range →* ℂˣ := u.comp e.symm.toMonoidHom
    have hv (a : A) : v (h.rangeRestrict a) = f a := by
      have he : e ((QuotientGroup.mk' h.ker) a) = h.rangeRestrict a := rfl
      change u (e.symm (h.rangeRestrict a)) = f a
      rw [← he, e.symm_apply_apply]
      rfl
    let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
      HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
    obtain ⟨z, hz⟩ := MonoidHom.domRestrict_surjective ℂ h.range v
    have hl (a : A) : (z a)^m = f a := calc
      (z a)^m = z (h a) := (z.map_pow a m).symm
      _ = v (h.rangeRestrict a) := DFunLike.congr_fun hz (h.rangeRestrict a)
      _ = f a := hv a
    let ψ : A →* rootsOfUnity (m*n) ℂ := z.codRestrict _ (fun a => by
      change (z a)^(m*n) = 1
      rw [pow_mul, hl]
      exact (χ a).property)
    exact ⟨ψ, MonoidHom.ext (fun a => Subtype.ext (hl a))⟩

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped BigOperators

variable (A : Type*) [CommGroup A] [Finite A]

private abbrev reduction (m n : ℕ) :
    (A →* rootsOfUnity (m*n) ℂ) →* (A →* rootsOfUnity n ℂ) :=
  MonoidHom.compHom (M := A) (rootPower m n)

private def liftKernelEquiv (m n : ℕ) :
    (reduction A m n).ker ≃ (A →* rootsOfUnity m ℂ) where
  toFun ψ := ((rootsOfUnity (m*n) ℂ).subtype.comp ψ.val).codRestrict _ (fun a =>
    congrArg (fun z : rootsOfUnity n ℂ => z.val) (DFunLike.congr_fun ψ.property a))
  invFun χ := ⟨(Subgroup.inclusion (rootsOfUnity_le_of_dvd (M := ℂ) (dvd_mul_right m n))).comp χ,
    MonoidHom.ext (fun a => Subtype.ext (χ a).property)⟩
  left_inv _ := Subtype.ext (MonoidHom.ext (fun _ => Subtype.ext rfl))
  right_inv _ := MonoidHom.ext (fun _ => Subtype.ext rfl)

theorem card_character_lifts (m n : ℕ) (χ : A →* rootsOfUnity n ℂ)
    (hχ : ∀ a : A, a^m = 1 → χ a = 1) :
    Nat.card {ψ : A →* rootsOfUnity (m*n) ℂ // (rootPower m n).comp ψ = χ} =
      Nat.card (powMonoidHom m : A →* A).ker := by
  obtain ⟨ψ, rfl⟩ := (character_lifts_iff m n χ).mpr hχ
  let r := reduction A m n
  change Nat.card (r ⁻¹' {r ψ}) = _
  rw [Nat.card_congr (r.fiberEquivKer ψ), Nat.card_congr (liftKernelEquiv A m n),
    card_characters_in_roots]

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

/-- Pullback along a surjection identifies maps on its target with maps
on its source that kill the kernel. -/
noncomputable def homEquivKillingKernel {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (hf : Function.Surjective f) :
    (B →* C) ≃ {g : A →* C // f.ker ≤ g.ker} where
  toFun h := ⟨h.comp f, fun x hx => by
    change h (f x) = 1
    rw [show f x = 1 from hx, map_one]⟩
  invFun g := (QuotientGroup.lift f.ker g.val g.property).comp
    (QuotientGroup.liftEquiv f.ker hf rfl).symm.toMonoidHom
  left_inv h := by
    ext b
    obtain ⟨x, rfl⟩ := hf b
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    have hn : f.ker ≤ (h.comp f).ker := fun y hy => by
      change h (f y) = 1
      rw [show f y = 1 from hy, map_one]
    change QuotientGroup.lift f.ker (h.comp f) hn (e.symm (f x)) = h (f x)
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl
  right_inv g := by
    apply Subtype.ext
    ext x
    let e := QuotientGroup.liftEquiv f.ker hf rfl
    change QuotientGroup.lift f.ker g.val g.property (e.symm (f x)) = g.val x
    rw [show e.symm (f x) = (x : A ⧸ f.ker) from e.symm_apply_apply (x : A ⧸ f.ker)]
    rfl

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

/-- A character misses the full cyclic target exactly when its top
prime-order character is trivial. -/
theorem not_surjective_to_cyclic_power_iff {A : Type*} [Group A] (p j : ℕ) [Fact p.Prime]
    (f : A →* rootsOfUnity (p^(j+1)) ℂ) :
    ¬ Function.Surjective f ↔ ∀ a, (f a : ℂˣ)^(p^j) = 1 :=
  not_onto_roots_iff p j f

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

private abbrev FactorOnto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

local instance cyclicFactorFiniteHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

theorem prod_onto_iff_restriction {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) :
    Function.Surjective (f.prod g) ↔ Function.Surjective f ∧
      Function.Surjective (g.comp f.ker.subtype) := by
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨a,ha⟩ := h (b,1)
      exact ⟨a,congrArg Prod.fst ha⟩
    · intro c
      obtain ⟨a,ha⟩ := h (1,c)
      exact ⟨⟨a,congrArg Prod.fst ha⟩,congrArg Prod.snd ha⟩
  · rintro ⟨hf,hg⟩ ⟨b,c⟩
    obtain ⟨a,ha⟩ := hf b
    obtain ⟨d,hd⟩ := hg ((g a)⁻¹*c)
    change g d = (g a)⁻¹*c at hd
    refine ⟨a*d, Prod.ext ?_ ?_⟩
    · change f (a*d) = b
      rw [map_mul, show f d = 1 from d.property,mul_one,ha]
    · change g (a*d) = c
      rw [map_mul,hd,mul_inv_cancel_left]

theorem prod_cyclic_power_onto_iff {A B : Type*} [Group A] [Group B] (p j : ℕ) [Fact p.Prime]
    (f : A →* B) (g : A →* rootsOfUnity ((p^j)*p) ℂ) :
    Function.Surjective (f.prod g) ↔ Function.Surjective f ∧
      ¬ f.ker ≤ ((rootPower (p^j) p).comp g).ker := by
  rw [prod_onto_iff_restriction]
  apply and_congr_right
  intro _
  classical
  apply not_iff_not.mp
  rw [not_not]
  have h : ∀ u : f.ker →* rootsOfUnity ((p^j)*p) ℂ, ¬ Function.Surjective u ↔
      ∀ a, (u a : ℂˣ)^(p^j) = 1 := by
    rw [← pow_succ]
    exact fun u => not_surjective_to_cyclic_power_iff p j u
  apply (h _).trans
  exact ⟨fun hu a ha => Subtype.ext (hu ⟨a,ha⟩),
    fun hu a => congrArg (fun z : rootsOfUnity p ℂ => z.val) (hu a.property)⟩

private theorem card_excluded_coordinates {A B : Type*} [CommGroup A] [Finite A]
    [CommGroup B] [Finite B] (p j : ℕ) [Fact p.Prime]
    (base : ∀ χ : B →* rootsOfUnity p ℂ, ∀ b : B, b^(p^j) = 1 → χ b = 1)
    (f : A →* B) (hf : Function.Surjective f) :
    Nat.card {g : A →* rootsOfUnity ((p^j)*p) ℂ //
      f.ker ≤ ((rootPower (p^j) p).comp g).ker} =
      Nat.card (B →* rootsOfUnity p ℂ) * Nat.card (powMonoidHom (p^j) : A →* A).ker := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let P := rootsOfUnity p ℂ
  let C := rootsOfUnity ((p^j)*p) ℂ
  let red (g : A →* C) := (rootPower (p^j) p).comp g
  let K := {χ : A →* P // f.ker ≤ χ.ker}
  let Bad := {g : A →* C // f.ker ≤ (red g).ker}
  let q (g : Bad) : K := ⟨red g.val,g.property⟩
  let e := homEquivKillingKernel (C := P) f hf
  let := Fintype.ofFinite K
  have fibers (χ : K) : Nat.card {g : Bad // q g = χ} =
      Nat.card (powMonoidHom (p^j) : A →* A).ker := by
    let eqv : {g : Bad // q g = χ} ≃ {g : A →* C // red g = χ.val} :=
      { toFun := fun g => ⟨g.val.val,congrArg Subtype.val g.property⟩
        invFun := fun g => ⟨⟨g.val, by rw [g.property]; exact χ.property⟩,
          Subtype.ext g.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eqv]
    apply card_character_lifts A (p^j) p χ.val
    intro a ha
    have he : (e.symm χ).comp f = χ.val := congrArg Subtype.val (e.apply_symm_apply χ)
    rw [← he]
    apply base (e.symm χ) (f a)
    rw [← map_pow, ha, map_one]
  change Nat.card Bad = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_sigma]
  simp_rw [fibers]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  simp [P]

theorem card_surjections_append_cyclic (A B : Type*) [CommGroup A] [Finite A]
    [CommGroup B] [Finite B] (p j : ℕ) [Fact p.Prime]
    (base : ∀ χ : B →* rootsOfUnity p ℂ, ∀ b : B, b^(p^j) = 1 → χ b = 1) :
    Nat.card (FactorOnto A (B × rootsOfUnity ((p^j)*p) ℂ)) =
      Nat.card (FactorOnto A B) * (Nat.card (powMonoidHom ((p^j)*p) : A →* A).ker -
        Nat.card (B →* rootsOfUnity p ℂ) * Nat.card (powMonoidHom (p^j) : A →* A).ker) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C := rootsOfUnity ((p^j)*p) ℂ
  let E := FactorOnto A B
  let Good (f : E) := {g : A →* C // ¬ f.val.ker ≤ ((rootPower (p^j) p).comp g).ker}
  let eqv : FactorOnto A (B × C) ≃ Σ f : E, Good f :=
    { toFun := fun h => by
        let f := (MonoidHom.fst B C).comp h.val
        let g := (MonoidHom.snd B C).comp h.val
        have hs : Function.Surjective (f.prod g) := by simpa [f,g] using h.property
        have hg := (prod_cyclic_power_onto_iff p j f g).mp hs
        exact ⟨⟨f,hg.1⟩,⟨g,hg.2⟩⟩
      invFun := fun ⟨f,g⟩ => ⟨f.val.prod g.val,(prod_cyclic_power_onto_iff p j _ _).mpr
        ⟨f.property,g.property⟩⟩
      left_inv := fun h => Subtype.ext (MonoidHom.prod_unique h.val)
      right_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl }
  let := Fintype.ofFinite E
  let := Fintype.ofFinite (A →* C)
  have fiber (f : E) : Nat.card (Good f) =
      Nat.card (powMonoidHom ((p^j)*p) : A →* A).ker -
        Nat.card (B →* rootsOfUnity p ℂ) * Nat.card (powMonoidHom (p^j) : A →* A).ker := by
    rw [← card_excluded_coordinates p j base f.val f.property, ← card_characters_in_roots]
    change Nat.card {g : A →* C // ¬ f.val.ker ≤ ((rootPower (p^j) p).comp g).ker} =
      Nat.card (A →* C) - Nat.card {g : A →* C // f.val.ker ≤ ((rootPower (p^j) p).comp g).ker}
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl _
  rw [Nat.card_congr eqv,Nat.card_sigma]
  simp_rw [fiber]
  change _ = Nat.card E * _
  simp [Nat.card_eq_fintype_card,Nat.mul_comm]

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

abbrev CyclicRow (p e : ℕ) := rootsOfUnity ((p^e)*p) ℂ
abbrev RowProduct (p : ℕ) {k : ℕ} (e : Fin k → ℕ) := (i : Fin k) → CyclicRow p (e i)
private abbrev RowOnto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

local instance rowsPrimeNeZero (p : ℕ) [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

private theorem root_has_power_preimage (p j k : ℕ) [Fact p.Prime] (hjk : j ≤ k)
    (x : CyclicRow p k) (hx : x^(p^j) = 1) : ∃ y : CyclicRow p k, y^p = x := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (x.val : ℂ) (Fact.out : p.Prime).pos
  have hv₀ : v ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : p.Prime).ne_zero] at hv
    exact x.val.ne_zero hv.symm
  let u := Units.mk0 v hv₀
  have hu : u^p = x.val := Units.ext (by simpa [u] using hv)
  have hsmall : u^(p^(j+1)) = 1 := by
    rw [pow_succ',pow_mul,hu]
    exact congrArg Subtype.val hx
  obtain ⟨d,hd⟩ := pow_dvd_pow p (Nat.succ_le_succ hjk)
  have hbig : u^((p^k)*p) = 1 := by
    rw [← pow_succ, hd, pow_mul, hsmall, one_pow]
  exact ⟨⟨u,hbig⟩,Subtype.ext hu⟩

private theorem row_characters_kill_lower_torsion (p j : ℕ) [Fact p.Prime] {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ i, j ≤ e i) (χ : RowProduct p e →* rootsOfUnity p ℂ)
    (b : RowProduct p e) (hb : b^(p^j) = 1) : χ b = 1 := by
  choose u hu using fun i => root_has_power_preimage p j (e i) (he i) (b i) (congrFun hb i)
  have h : u^p = b := funext hu
  rw [← h,map_pow]
  exact Subtype.ext (χ u).property

private theorem row_product_prime_characters (p : ℕ) [Fact p.Prime] {k : ℕ} (e : Fin k → ℕ) :
    Nat.card (RowProduct p e →* rootsOfUnity p ℂ) = p^k := by
  let inc (i : Fin k) := Subgroup.inclusion (rootsOfUnity_le_of_dvd (M := ℂ)
    (dvd_mul_left p (p^(e i))))
  let eqv : (powMonoidHom p : RowProduct p e →* RowProduct p e).ker ≃ (Fin k → rootsOfUnity p ℂ) :=
    { toFun := fun b i => ⟨(b.val i).val,congrArg Subtype.val (congrFun b.property i)⟩
      invFun := fun a => ⟨fun i => inc i (a i),funext (fun i => Subtype.ext (a i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_characters_in_roots,Nat.card_congr eqv,Nat.card_fun,Nat.card_fin,Complex.card_rootsOfUnity]

theorem card_ordered_surjections (p : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] [Finite A]
    (k : ℕ) (e : Fin k → ℕ) (he : Antitone e) :
    Nat.card (RowOnto A (RowProduct p e)) = ∏ i : Fin k,
      (Nat.card (powMonoidHom ((p^(e i))*p) : A →* A).ker -
       p^(i : ℕ) * Nat.card (powMonoidHom (p^(e i)) : A →* A).ker) := by
  induction k with
  | zero =>
    let : Subsingleton (RowOnto A (RowProduct p e)) :=
      ⟨fun f g => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
    let : Unique (RowOnto A (RowProduct p e)) :=
      uniqueOfSubsingleton ⟨1, fun b => ⟨1,Subsingleton.elim _ _⟩⟩
    simp
  | succ k ih =>
    let e₀ (i : Fin k) := e i.castSucc
    let B := RowProduct p e₀
    let C := CyclicRow p (e (Fin.last k))
    let split : RowProduct p e ≃* B × C :=
      { toEquiv := (Fin.snocEquiv (fun i => CyclicRow p (e i))).symm.trans (Equiv.prodComm _ _)
        map_mul' := fun _ _ => rfl }
    have he₀ : Antitone e₀ := fun _ _ h => he h
    have hcard : Nat.card (RowOnto A (RowProduct p e)) = Nat.card (RowOnto A (B × C)) := by
      apply Nat.card_congr (Equiv.subtypeEquiv split.monoidHomCongrRightEquiv (fun f => ?_))
      constructor
      · intro h
        exact split.surjective.comp h
      · intro h b
        obtain ⟨a,ha⟩ := h (split b)
        exact ⟨a,split.injective ha⟩
    have hmin (i : Fin k) : e (Fin.last k) ≤ e₀ i := he (Fin.le_last _)
    rw [hcard,card_surjections_append_cyclic A B p (e (Fin.last k))
      (row_characters_kill_lower_torsion p _ e₀ hmin),
      row_product_prime_characters p e₀,ih e₀ he₀,Fin.prod_univ_castSucc]
    rfl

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

end Syxtek.CohenLenstra

open Syxtek.CohenLenstra
open scoped BigOperators Classical

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R1.H2 := by
  intro p _ _ B hB hg
  classical
  let : Finite B := hB
  obtain ⟨k,e,he,⟨iso⟩⟩ := exists_ordered_row_product p B hg
  refine ⟨k,e,he,?_⟩
  intro A _ _
  have transport : Nat.card {f : A →* B // Function.Surjective f} =
      Nat.card {f : A →* RowProduct p e // Function.Surjective f} := by
    apply Nat.card_congr (Equiv.subtypeEquiv iso.monoidHomCongrRightEquiv (fun f => ?_))
    constructor
    · exact fun h => iso.surjective.comp h
    · intro h b
      obtain ⟨a,ha⟩ := h (iso b)
      exact ⟨a,iso.injective ha⟩
  rw [transport]
  simpa only [pow_succ] using card_ordered_surjections p A k e he

end
