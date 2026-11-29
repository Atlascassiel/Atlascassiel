import CohenLenstra.CyclicFactorExtension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A product formula for every finite abelian p-group target

The row exponents are sorted from largest to smallest. Each factor
counts the choices of one further coordinate of a surjection.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

abbrev CyclicRow (p e : ℕ) := rootsOfUnity ((p^e)*p) ℂ
abbrev RowProduct (p : ℕ) {k : ℕ} (e : Fin k → ℕ) := (i : Fin k) → CyclicRow p (e i)
private abbrev Onto (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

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
    Nat.card (Onto A (RowProduct p e)) = ∏ i : Fin k,
      (Nat.card (powMonoidHom ((p^(e i))*p) : A →* A).ker -
       p^(i : ℕ) * Nat.card (powMonoidHom (p^(e i)) : A →* A).ker) := by
  induction k with
  | zero =>
    let : Subsingleton (Onto A (RowProduct p e)) :=
      ⟨fun f g => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
    let : Unique (Onto A (RowProduct p e)) :=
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
    have hcard : Nat.card (Onto A (RowProduct p e)) = Nat.card (Onto A (B × C)) := by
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
  let eqv : (B ≃* B) ≃ Onto B B :=
    { toFun := fun v => ⟨v.toMonoidHom,v.surjective⟩
      invFun := fun f => MulEquiv.ofBijective f.val
        ⟨(Finite.injective_iff_surjective).mpr f.property,f.property⟩
      left_inv := fun _ => MulEquiv.ext (fun _ => rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact (Nat.card_congr eqv).trans (card_ordered_surjections p B k e he)

end Syxtek.CohenLenstra
