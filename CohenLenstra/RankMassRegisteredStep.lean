import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3
import Mathlib

/-! # Finite mass of a terminating p-rank history

The partition process is due to Jason Fulman and Nathan Kaplan. I prove
the finite group hypothesis of reduction R3 for every eligible prime and target.
Credit: @Atlascassiel (Syxtek).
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

/-- Specializing the same count to the target gives its automorphism denominator. -/
theorem card_ordered_automorphisms (p : ℕ) [Fact p.Prime]
    (k : ℕ) (e : Fin k → ℕ) (he : Antitone e) :
    Nat.card (RowProduct p e ≃* RowProduct p e) = ∏ i : Fin k,
      (Nat.card (powMonoidHom ((p^(e i))*p) : RowProduct p e →* RowProduct p e).ker -
       p^(i : ℕ) * Nat.card (powMonoidHom (p^(e i)) : RowProduct p e →* RowProduct p e).ker) := by
  let B := RowProduct p e
  let eqv : (B ≃* B) ≃ RowOnto B B :=
    { toFun := fun v => ⟨v.toMonoidHom,v.surjective⟩
      invFun := fun f => MulEquiv.ofBijective f.val
        ⟨(Finite.injective_iff_surjective).mpr f.property,f.property⟩
      left_inv := fun _ => MulEquiv.ext (fun _ => rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact (Nat.card_congr eqv).trans (card_ordered_surjections p B k e he)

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

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

theorem row_rank_le {m : ℕ} (e : Fin m → ℕ) (j : ℕ) : rowRank e j ≤ m := by
  simpa [rowRank] using (Finset.card_le_univ (Finset.univ.filter fun i => j ≤ e i))

theorem row_at_least_iff {m : ℕ} (e : Fin m → ℕ) (he : Antitone e) (j : ℕ) (i : Fin m) :
    j ≤ e i ↔ (i : ℕ) < rowRank e j := by
  constructor
  · intro hi
    have incl : Finset.Iic i ⊆ Finset.univ.filter (fun a => j ≤ e a) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans (he (Finset.mem_Iic.mp ha))⟩
    simpa [rowRank,Fin.card_Iic] using Finset.card_le_card incl
  · intro hi
    by_contra! h
    have incl : Finset.univ.filter (fun a => j ≤ e a) ⊆ Finset.Iio i := by
      intro a ha
      apply Finset.mem_Iio.mpr
      by_contra! hai
      exact (Nat.not_le_of_lt h) ((Finset.mem_filter.mp ha).2.trans (he hai))
    have contra : rowRank e j ≤ (i : ℕ) := by simpa [rowRank,Fin.card_Iio] using Finset.card_le_card incl
    omega

theorem row_at_eq_iff {m : ℕ} (e : Fin m → ℕ) (he : Antitone e) (j : ℕ) (i : Fin m) :
    e i = j ↔ rowRank e (j+1) ≤ (i : ℕ) ∧ (i : ℕ) < rowRank e j := by
  have a := row_at_least_iff e he j i
  have b := row_at_least_iff e he (j+1) i
  omega

theorem partition_fiber_product {M : Type*} [CommMonoid M] {m k : ℕ} (e : Fin m → ℕ)
    (he : Antitone e) (hlt : ∀ i, e i < k) (v : ℕ → M) :
    (∏ i, v (rowRank e (e i) - (i : ℕ))) =
      ∏ j ∈ Finset.range k, ∏ t ∈ Finset.range (rowRank e j-rowRank e (j+1)), v (t+1) := by
  classical
  let h := rowRank e
  have bounds (j : ℕ) (i : Fin m) (hi : i ∈ Finset.univ.filter fun a => e a = j) :
      h (j+1) ≤ (i : ℕ) ∧ (i : ℕ) < h j := (row_at_eq_iff e he j i).mp (Finset.mem_filter.mp hi).2
  have fiber (j : ℕ) :
      (∏ i ∈ Finset.univ.filter (fun a => e a = j), v (h (e i)-(i : ℕ))) =
      ∏ t ∈ Finset.range (h j-h (j+1)), v (t+1) := by
    apply Finset.prod_bij (fun (i : Fin m) _ => h j - (i : ℕ) - 1)
    · intro i hi
      have hb := bounds j i hi
      apply Finset.mem_range.mpr
      omega
    · intro a ha b hb hab
      have ba := bounds j a ha
      have bb := bounds j b hb
      apply Fin.ext
      omega
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      have hm : h j ≤ m := row_rank_le e j
      let i : Fin m := ⟨h j-t-1,by omega⟩
      have eqi : e i = j := (row_at_eq_iff e he j i).mpr (by
        change h (j+1) ≤ h j-t-1 ∧ h j-t-1 < h j
        omega)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eqi⟩,by dsimp [i]; omega⟩
    · intro i hi
      have hb := bounds j i hi
      rw [(Finset.mem_filter.mp hi).2]
      congr 1
      omega
  have mem (i : Fin m) (_ : i ∈ Finset.univ) : e i ∈ Finset.range k := Finset.mem_range.mpr (hlt i)
  calc
    _ = ∏ j ∈ Finset.range k, ∏ i ∈ Finset.univ.filter (fun a => e a = j), v (h (e i)-(i : ℕ)) :=
      (Finset.prod_fiberwise_of_maps_to mem (fun i => v (h (e i)-(i : ℕ)))).symm
    _ = _ := Finset.prod_congr rfl (fun j _ => fiber j)

theorem partition_column_squares {m k : ℕ} (e : Fin m → ℕ) (hlt : ∀ i, e i < k) :
    (∑ i, ∑ t ∈ Finset.range (e i+1), rowRank e t) =
      ∑ t ∈ Finset.range k, rowRank e t * rowRank e t := by
  let h := rowRank e
  have row (i : Fin m) :
      (∑ t ∈ Finset.range (e i+1), h t) = ∑ t ∈ Finset.range k, if t ≤ e i then h t else 0 := by
    calc
      _ = ∑ t ∈ Finset.range (e i+1), if t ≤ e i then h t else 0 :=
        Finset.sum_congr rfl fun t ht => (if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).symm
      _ = _ := Finset.sum_subset (fun _ ht => Finset.mem_range.mpr ((Finset.mem_range.mp ht).trans_le (hlt i))) (fun t _ hnot => by
        have hn : ¬ t ≤ e i := fun hh => hnot (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hh))
        simp [hn])
  change (∑ i, ∑ t ∈ Finset.range (e i+1), h t) = _
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp [h,rowRank]

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def rankEta (p m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1-1/(p : ℝ)^(i+1))
noncomputable def rankInitial (p r : ℕ) : ℝ := 1/((p : ℝ)^(r*r)*(rankEta p r)^2)
noncomputable def rankTransition (p r s : ℕ) : ℝ :=
  (rankEta p r)^2 / ((p : ℝ)^(s*s)*(rankEta p s)^2*rankEta p (r-s))

theorem rank_eta_pos {p : ℕ} (hp : 1 < p) (m : ℕ) : 0 < rankEta p m := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  apply Finset.prod_pos
  intro i _
  have hi : 1 < (p : ℝ)^(i+1) := one_lt_pow₀ hp' (Nat.succ_ne_zero _)
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hi)

theorem rank_path_product (p : ℕ) (hp : 1 < p) (h : ℕ → ℕ) (k : ℕ) :
    rankInitial p (h 0) * (∏ j ∈ Finset.range k, rankTransition p (h j) (h (j+1))) =
      1 / ((p : ℝ)^(∑ j ∈ Finset.range (k+1), h j*h j) * (rankEta p (h k))^2 *
        (∏ j ∈ Finset.range k, rankEta p (h j-h (j+1)))) := by
  have pn : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hp).ne'
  have en (a : ℕ) := (rank_eta_pos hp a).ne'
  have prodne (n : ℕ) : (∏ j ∈ Finset.range n, rankEta p (h j-h (j+1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => en _)
  induction k with
  | zero => simp [rankInitial]
  | succ k ih =>
    rw [Finset.prod_range_succ,← mul_assoc,ih,Finset.prod_range_succ,
      Finset.sum_range_succ (fun j => h j*h j) (k+1),pow_add]
    unfold rankTransition
    field_simp [pn,en,prodne]

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

private theorem real_row_factor (p t r i : ℕ) (hp : 1 < p) (hi : i ≤ r) :
    ((p^(t+r)-p^i*p^t : ℕ) : ℝ) = (p : ℝ)^(t+r)*(1-1/(p : ℝ)^(r-i)) := by
  have le : p^i*p^t ≤ p^(t+r) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have pn : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hp).ne'
  have splitP : (p : ℝ)^r = (p : ℝ)^i*(p : ℝ)^(r-i) := by
    rw [← pow_add,show i+(r-i)=r by omega]
  rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,pow_add,splitP]
  field_simp [pn]

theorem partition_aut_mass (p : ℕ) [Fact p.Prime] {m k : ℕ} (e : Fin m → ℕ)
    (he : Antitone e) (hlt : ∀ i, e i < k) :
    (Nat.card (RowProduct p e ≃* RowProduct p e) : ℝ) =
      (p : ℝ)^(∑ j ∈ Finset.range k, rowRank e j * rowRank e j) *
        ∏ j ∈ Finset.range k, rankEta p (rowRank e j-rowRank e (j+1)) := by
  let h := rowRank e
  let F (n : ℕ) := ∑ t ∈ Finset.range n, h t
  let B := RowProduct p e
  have tors (n : ℕ) : Nat.card (powMonoidHom (p^n) : B →* B).ker = p^(F n) := profile_row_product p e n
  have factor (i : Fin m) :
      ((Nat.card (powMonoidHom ((p^(e i))*p) : B →* B).ker -
        p^(i : ℕ)*Nat.card (powMonoidHom (p^(e i)) : B →* B).ker : ℕ) : ℝ) =
        (p : ℝ)^(F (e i+1)) * (1-1/(p : ℝ)^(h (e i)-(i : ℕ))) := by
    rw [← pow_succ,tors,tors,show F (e i+1) = F (e i)+h (e i) from Finset.sum_range_succ ..]
    exact real_row_factor p _ _ _ (Fact.out : p.Prime).one_lt ((row_at_least_iff e he (e i) i).mp le_rfl).le
  rw [card_ordered_automorphisms p m e he,Nat.cast_prod]
  change (∏ i : Fin m, ((Nat.card (powMonoidHom ((p^(e i))*p) : B →* B).ker -
    p^(i : ℕ)*Nat.card (powMonoidHom (p^(e i)) : B →* B).ker : ℕ) : ℝ)) = _
  simp only [factor,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have cols : (∑ i, F (e i+1)) = ∑ t ∈ Finset.range k, rowRank e t * rowRank e t :=
    partition_column_squares e hlt
  rw [cols]
  exact congrArg (_ * ·) (partition_fiber_product e he hlt (fun n => 1-1/(p : ℝ)^n))

theorem terminated_path_mass (p : ℕ) [Fact p.Prime] {m k : ℕ} (e : Fin m → ℕ)
    (he : Antitone e) (hlt : ∀ i, e i < k) (endRank : rowRank e k = 0) :
    rankInitial p (rowRank e 0) * (∏ j ∈ Finset.range k, rankTransition p (rowRank e j) (rowRank e (j+1))) =
      1 / (Nat.card (RowProduct p e ≃* RowProduct p e) : ℝ) := by
  rw [rank_path_product p (Fact.out : p.Prime).one_lt,Finset.sum_range_succ,endRank,partition_aut_mass p e he hlt]
  simp [rankEta]

end Syxtek.CohenLenstra

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

private theorem profile_at_zero (p : ℕ) (A : Type*) [CommGroup A] : torsionProfile p A 0 = 1 := by
  unfold torsionProfile
  simp

theorem finite_rank_transition_mass :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H3 := by
  classical
  intro p _ _ G _ _ hg
  obtain ⟨m,e,sorted,⟨iso⟩⟩ := exists_ordered_row_product p G hg
  let k := 1+∑ i, e i
  have below (i : Fin m) : e i < k := by
    have hi := Finset.single_le_sum (fun a (_ : a ∈ Finset.univ) => Nat.zero_le (e a)) (Finset.mem_univ i)
    dsimp [k]
    omega
  have killed (x : G) : x^(p^k) = 1 := by
    apply iso.injective
    rw [map_pow,map_one]
    funext i
    have small : (iso x i)^(p^(e i+1)) = 1 := by
      apply Subtype.ext
      change (iso x i).val^(p^(e i+1)) = 1
      rw [pow_succ]
      exact (iso x i).property
    obtain ⟨n,hn⟩ := pow_dvd_pow p (show e i+1 ≤ k by have := below i; omega)
    change (iso x i)^(p^k) = 1
    rw [hn,pow_mul,small,one_pow]
  have endRank : rowRank e k = 0 := row_rank_terminates e
  refine ⟨rowRank e,k,row_rank_antitone e,endRank,?_,?_⟩
  · intro A _ _
    have tg (j : ℕ) : torsionProfile p G j = p^(∑ i ∈ Finset.range j, rowRank e i) :=
      (torsion_profile_congr iso p j).trans (profile_row_product p e j)
    constructor
    · intro h
      let S : Sylow p A := default
      refine ⟨S,(p_group_iso_iff_bounded_profile p k S G S.isPGroup' hg killed).mpr ?_⟩
      intro j hj
      rw [← torsion_profile_sylow p A S j]
      cases j with
      | zero => rw [profile_at_zero,profile_at_zero]
      | succ j => exact (h j (by omega)).trans (tg (j+1)).symm
    · rintro ⟨S,⟨v⟩⟩ j _
      exact (torsion_profile_sylow p A S (j+1)).trans ((torsion_profile_congr v p (j+1)).trans (tg (j+1)))
  · have a := Nat.card_congr (MulAut.congr iso).toEquiv
    have eq := terminated_path_mass p e sorted below endRank
    rw [← a] at eq
    exact eq

end Syxtek.CohenLenstra

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H3 := Syxtek.CohenLenstra.finite_rank_transition_mass

end
