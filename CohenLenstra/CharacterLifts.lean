import CohenLenstra.CyclicQuotients
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lifting finite characters by testing them on torsion

A character with values in the nth roots of unity lifts through the
mth power map exactly when it is trivial on every element killed by m.
This lets one test an unramified cubic character on 3-torsion ideal classes.
-/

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
