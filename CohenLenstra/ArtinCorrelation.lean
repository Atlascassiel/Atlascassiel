import CohenLenstra.CharacterLifts
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting character lifts by evaluating on torsion

The signed correlation counts trivial restrictions. For a prime target,
each nontrivial restriction has a kernel of index p and contributes zero.
-/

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

theorem character_lift_weight (m p : ℕ) [Fact p.Prime] (χ : A →* rootsOfUnity p ℂ) :
    ((p : ℤ)-1) * (Nat.card {ψ : A →* rootsOfUnity (m*p) ℂ //
      (rootPower m p).comp ψ = χ} : ℤ) =
    (p : ℤ) * (Nat.card (χ.comp (powMonoidHom m : A →* A).ker.subtype).ker : ℤ) -
      Nat.card (powMonoidHom m : A →* A).ker := by
  let H := (powMonoidHom m : A →* A).ker
  let f := χ.comp H.subtype
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : Fact (Nat.card (rootsOfUnity p ℂ)).Prime := ⟨by
    rw [Complex.card_rootsOfUnity]; exact Fact.out⟩
  by_cases hχ : ∀ a : A, a^m = 1 → χ a = 1
  · rw [card_character_lifts A m p χ hχ]
    have hall : f.ker = ⊤ := top_unique (fun a _ => hχ a.val a.property)
    have hc : Nat.card f.ker = Nat.card H := by rw [hall, Nat.card_congr Subgroup.topEquiv.toEquiv]
    change ((p : ℤ)-1) * Nat.card H = p * (Nat.card f.ker : ℤ) - Nat.card H
    rw [hc]
    ring
  · let : IsEmpty {ψ : A →* rootsOfUnity (m*p) ℂ // (rootPower m p).comp ψ = χ} :=
      ⟨fun ψ => hχ ((character_lifts_iff m p χ).mp ⟨ψ.val,ψ.property⟩)⟩
    have hne : f ≠ 1 := fun he => hχ (fun a ha => DFunLike.congr_fun he (⟨a,ha⟩ : H))
    obtain hr | hr := f.range.eq_bot_or_eq_top_of_prime_card
    · exact (hne (MonoidHom.range_eq_bot_iff.mp hr)).elim
    have hc := f.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hr,
      Nat.card_congr Subgroup.topEquiv.toEquiv, Complex.card_rootsOfUnity] at hc
    have hz : (Nat.card H : ℤ) = (p : ℤ) * Nat.card f.ker := by exact_mod_cast hc
    change ((p : ℤ)-1) * (Nat.card {ψ : A →* rootsOfUnity (m*p) ℂ //
      (rootPower m p).comp ψ = χ} : ℤ) = p * (Nat.card f.ker : ℤ) - Nat.card H
    simp [hz]

local instance artinFiniteHom {B : Type*} [Group B] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

@[instance_reducible] noncomputable def rootCharacterFintype (n : ℕ) [NeZero n] :
    Fintype (A →* rootsOfUnity n ℂ) := Fintype.ofFinite _

attribute [local instance] rootCharacterFintype

private theorem sum_lift_card (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (powMonoidHom (m*n) : A →* A).ker =
      ∑ χ : A →* rootsOfUnity n ℂ, Nat.card {ψ : A →* rootsOfUnity (m*n) ℂ //
        (rootPower m n).comp ψ = χ} := by
  let e := Equiv.sigmaFiberEquiv (fun ψ : A →* rootsOfUnity (m*n) ℂ => (rootPower m n).comp ψ)
  rw [← card_characters_in_roots (m*n) A, ← Nat.card_congr e, Nat.card_sigma]

theorem torsion_card_mul_le (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (powMonoidHom (m*n) : A →* A).ker ≤
      Nat.card (powMonoidHom m : A →* A).ker * Nat.card (powMonoidHom n : A →* A).ker := by
  rw [sum_lift_card]
  calc
    _ ≤ ∑ _ : A →* rootsOfUnity n ℂ, Nat.card (powMonoidHom m : A →* A).ker := by
        apply Finset.sum_le_sum
        intro χ _
        by_cases hχ : ∀ a : A, a^m = 1 → χ a = 1
        · exact (card_character_lifts A m n χ hχ).le
        · let : IsEmpty {ψ : A →* rootsOfUnity (m*n) ℂ // (rootPower m n).comp ψ = χ} :=
            ⟨fun ψ => hχ ((character_lifts_iff m n χ).mp ⟨ψ.val,ψ.property⟩)⟩
          simp
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, card_characters_in_roots, mul_comm]
      simp

local instance artinPrimeNeZero (p : ℕ) [Fact p.Prime] : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

theorem torsion_from_character_evaluations (m p : ℕ) [NeZero m] [Fact p.Prime] :
    ((p : ℤ)-1) * (Nat.card (powMonoidHom (m*p) : A →* A).ker : ℤ) =
      ∑ χ : A →* rootsOfUnity p ℂ,
        ((p : ℤ) * (Nat.card (χ.comp (powMonoidHom m : A →* A).ker.subtype).ker : ℤ) -
          Nat.card (powMonoidHom m : A →* A).ker) := by
  have h : (Nat.card (powMonoidHom (m*p) : A →* A).ker : ℤ) =
      ∑ χ : A →* rootsOfUnity p ℂ, (Nat.card {ψ : A →* rootsOfUnity (m*p) ℂ //
        (rootPower m p).comp ψ = χ} : ℤ) := by exact_mod_cast sum_lift_card A m p
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun χ _ => character_lift_weight A m p χ)

end Syxtek.CohenLenstra
