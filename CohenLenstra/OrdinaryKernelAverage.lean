import CohenLenstra.ClassifiedExtensions
import CohenLenstra.ExtensionCount
import CohenLenstra.ExtensionMarkEquiv
import CohenLenstra.SurjectionMoments

/-!
# Marked kernel polynomials are averages of ordinary quotient counts

For each target G and degree k a single finite list of p-groups works
for every finite abelian source. Each entry carries the same weight.
This combines the classification of extensions with the double count
and the formula for surjections to an elementary abelian group.
-/

namespace Syxtek.CohenLenstra

open ExtensionMarks
open scoped BigOperators

local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

noncomputable local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Fintype (Onto A B) := Fintype.ofFinite _

theorem ordinary_kernel_average (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (B : I → CommGrpCat.{0}),
      0 < Fintype.card I ∧ (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧
      ∀ (A : Type) [CommGroup A] [Finite A],
        (∑ f : Onto A G, momentFactor p k
          (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker)) =
          (∑ i, (Nat.card (Onto A (B i)) : ℝ)) / Fintype.card I := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C := rootsOfUnity p ℂ
  let E := Fin k → C
  have hc : Nat.card C = p := Complex.card_rootsOfUnity _
  have he (x : E) : x^p = 1 := by
    funext j
    change (x j)^p = 1
    rw [← hc]
    exact pow_card_eq_one'
  obtain ⟨I,inst,B,S,hcard,hB,hclass⟩ := ClassifiedExtensions.finite_family p G E hg he
  have hpos : 0 < Fintype.card I := by rw [← Nat.card_eq_fintype_card,hcard]; exact Nat.card_pos
  refine ⟨I,inst,B,hpos,hB,?_⟩
  intro A _ _
  have (i : I) : Finite (B i) := (hB i).1
  have cover (m : Mark A G E) : ∃! i, ∃ v : Onto A (B i), ExtensionMarks.mark (S i) v = m := by
    obtain ⟨N,T,href⟩ := exists_realizing_extension m
    let v₀ : Onto A (A ⧸ N) := ⟨QuotientGroup.mk' N,QuotientGroup.mk'_surjective N⟩
    obtain ⟨i,⟨e⟩,unique⟩ := hclass (A ⧸ N) T
    refine ⟨i,⟨_,(same_mark_of_equiv T (S i) e.symm v₀).trans href⟩,?_⟩
    rintro j ⟨w,hw⟩
    exact unique j (equiv_of_same_mark (S j) T w v₀ (hw.trans href.symm))
  have count := ordinary_extension_sum (A := A) (G := G) (E := E) (fun i => ↥(B i)) (fun i => (S i).rightHom)
    (fun i => (S i).rightHom_surjective) (fun i => leftEndpoint (S i)) cover
  have hterm (f : Onto A G) : momentFactor p k (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker) =
      (Nat.card (Onto f.val.ker E) : ℝ) := (card_surjections_elementary p f.val.ker C hc k).symm
  simp_rw [hterm]
  apply (eq_div_iff (by exact_mod_cast hpos.ne')).mpr
  rw [← Nat.card_eq_fintype_card,hcard]
  exact_mod_cast count.symm

end Syxtek.CohenLenstra
