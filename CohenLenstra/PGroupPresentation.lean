import CohenLenstra.IntegerPresentation
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# A free presentation adapted to elementary kernels

Every finite abelian p-group has a free integer presentation in which all
relations are multiples of p. This is what makes the relation data of an
extension by a group of exponent p independent of the generator lifts.
-/

namespace Syxtek.CohenLenstra.IntegerPresentation

theorem finite_p_group_presentation (p : ℕ) [Fact p.Prime]
    (G : Type*) [CommGroup G] [Finite G] (hg : IsPGroup p G) :
    ∃ (ι : Type) (_ : Fintype ι) (f : (ι → ℤ) →+ Additive G) (s : (ι → ℤ) →+ (ι → ℤ)),
      Function.Surjective f ∧ Function.Injective s ∧ s.range = f.ker ∧
      ∀ (E : Type) [AddCommGroup E], (∀ a : E, (p : ℤ) • a = 0) →
        ∀ d : (ι → ℤ) →+ E, d.comp s = 0 := by
  classical
  obtain ⟨ι,_,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hd (i : ι) : p ∣ n i := by
    let C (i : ι) := Multiplicative (ZMod (n i))
    let q := Pi.evalMonoidHom C i
    have hq : Function.Surjective q := by
      intro a
      exact ⟨Pi.mulSingle i a, Pi.mulSingle_eq_same i a⟩
    have hgi := hg.of_surjective (q.comp e.toMonoidHom) (hq.comp e.surjective)
    have : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    have hc : Nat.card (C i) = n i := by
      change Nat.card (ZMod (n i)) = n i
      rw [Nat.card_eq_fintype_card,ZMod.card]
    obtain ⟨k,hk⟩ := hgi.exists_card_eq
    have hni := hc.symm.trans hk
    cases k with
    | zero => have := hn i; rw [hni,pow_zero] at this; omega
    | succ t => rw [hni,pow_succ]; exact dvd_mul_left _ _
  let ea : Additive G ≃+ ((i : ι) → ZMod (n i)) :=
    (e.trans (MulEquiv.piMultiplicative (fun i => ZMod (n i))).symm).toAdditive
  let f := ea.symm.toAddMonoidHom.comp (residues n)
  refine ⟨ι,inferInstance,f,relations n,ea.symm.surjective.comp (residues_surjective n),
    relations_injective n (fun i => (Nat.zero_lt_of_lt (hn i)).ne'),?_,?_⟩
  · rw [range_relations]
    ext x
    change residues n x = 0 ↔ ea.symm (residues n x) = 0
    exact ea.symm.map_eq_zero_iff.symm
  · intro E _ hE d
    exact kill_relations p hE n hd d

end Syxtek.CohenLenstra.IntegerPresentation
