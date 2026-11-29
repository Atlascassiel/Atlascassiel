import CohenLenstra.ExactProfileCriterion

/-! # Recognize a Sylow group using a single group of cyclic characters -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped Classical NumberField

universe u

private noncomputable def charactersKilledEquiv (A : Type*) [CommGroup A]
    (m n : ℕ) (hm : m ∣ n) :
    (powMonoidHom m : (A →* rootsOfUnity n ℂ) →* (A →* rootsOfUnity n ℂ)).ker ≃
      (A →* rootsOfUnity m ℂ) where
  toFun f := ((rootsOfUnity n ℂ).subtype.comp f.val).codRestrict _ (fun a => by
    have h := DFunLike.congr_fun f.property a
    exact congrArg Subtype.val h)
  invFun g := ⟨(Subgroup.inclusion (rootsOfUnity_le_of_dvd (M := ℂ) hm)).comp g, by
    apply MonoidHom.ext
    intro a
    exact Subtype.ext (g a).property⟩
  left_inv f := by apply Subtype.ext; ext a; rfl
  right_inv g := by ext a; rfl

theorem torsion_profile_cyclic_characters (p k j : ℕ) (hj : j ≤ k)
    (A : Type*) [CommGroup A] [Finite A] :
    torsionProfile p (A →* rootsOfUnity (p^k) ℂ) j = torsionProfile p A j :=
  (Nat.card_congr (charactersKilledEquiv A _ _ (pow_dvd_pow p hj))).trans
    (card_characters_in_roots _ A)

theorem truncated_characters_iso_iff (p k : ℕ) [Fact p.Prime]
    (A G : Type*) [CommGroup A] [Finite A] [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (kill : ∀ x : G, x^(p^k)=1) (P : Sylow p A) :
    Nonempty ((A →* rootsOfUnity (p^(k+1)) ℂ) ≃* G) ↔ Nonempty (P ≃* G) := by
  let C := A →* rootsOfUnity (p^(k+1)) ℂ
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : Finite C := Finite.of_injective (fun f : C => (f : A → rootsOfUnity (p^(k+1)) ℂ))
    DFunLike.coe_injective
  have hc : IsPGroup p C := fun f => ⟨k+1,MonoidHom.ext (fun a => Subtype.ext (f a).property)⟩
  change Nonempty (C ≃* G) ↔ _
  rw [p_group_iso_iff_bounded_profile p k C G hc hg kill,
      p_group_iso_iff_bounded_profile p k P G P.isPGroup' hg kill]
  constructor <;> intro h j hj
  · rw [← torsion_profile_sylow p A P j,← torsion_profile_cyclic_characters p (k+1) j hj A]
    exact h j hj
  · rw [torsion_profile_cyclic_characters p (k+1) j hj A,torsion_profile_sylow p A P j]
    exact h j hj

def HasQuadTruncatedCharacters (p k : ℕ) (G : Type*) [CommGroup G] (d : ℤ) : Prop :=
  ∃ (hsf : Squarefree d) (hne : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hsf⟩
    letI : Fact (d ≠ 1) := ⟨hne⟩
    Nonempty ((ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)) →* rootsOfUnity (p^(k+1)) ℂ) ≃* G)

theorem truncated_characters_iff_quad_iso (p k : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G) (kill : ∀ x : G, x^(p^k)=1) (d : ℤ) :
    HasQuadTruncatedCharacters p k G d ↔ HasQuadPSylowIso p G d := by
  constructor
  · rintro ⟨hs,hn,h⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    let P : Sylow p A := default
    exact ⟨hs,hn,P,(truncated_characters_iso_iff p k A G hg kill P).mp h⟩
  · rintro ⟨hs,hn,P,h⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    exact ⟨hs,hn,(truncated_characters_iso_iff p k _ G hg kill P).mpr h⟩

noncomputable def quadraticTruncatedCharacterFrequency (p : ℕ) (G : Type*) [CommGroup G] (X : ℕ) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter
    (HasQuadTruncatedCharacters p ((Nat.card G).factorization p) G)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card

theorem quadratic_truncated_character_frequency_eq (p : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G) (X : ℕ) :
    quadraticTruncatedCharacterFrequency p G X =
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) / (imagQuadRadicandsUpTo X).card := by
  have kill (x : G) : x^(p^((Nat.card G).factorization p)) = 1 := by
    obtain ⟨k,hk⟩ := hg.exists_card_eq
    rw [hk,Nat.factorization_pow_self (Fact.out : p.Prime),← hk]
    exact pow_card_eq_one'
  have e : HasQuadTruncatedCharacters p ((Nat.card G).factorization p) G = HasQuadPSylowIso p G :=
    funext fun d => propext (truncated_characters_iff_quad_iso p _ G hg kill d)
  simp only [quadraticTruncatedCharacterFrequency,e]

def QuadraticTruncatedCharacterLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G], IsPGroup p G →
    Tendsto (quadraticTruncatedCharacterFrequency p G) atTop (nhds (cohenLenstraWeight p 0 G))

theorem exact_quadratic_iff_truncated_characters :
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.{u}) ↔
      QuadraticTruncatedCharacterLaws.{u} := by
  constructor <;> intro h p _ hp G _ _ hg
  · simpa only [funext (quadratic_truncated_character_frequency_eq p G hg)] using h p hp G hg
  · simpa only [funext (quadratic_truncated_character_frequency_eq p G hg)] using h p hp G hg

end Syxtek.CohenLenstra
