import CohenLenstra.CyclicQuotients

/-!
# Cyclic quotient counts at every prime power

For a finite abelian group, the number of maps onto a cyclic group of
order p^(j+1) is the increase from p^j-torsion to p^(j+1)-torsion.
The complex roots of unity give compatible cyclic targets at every level.
-/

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
