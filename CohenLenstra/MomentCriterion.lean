import CohenLenstra.EulerMass
import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-!
# A sufficient moment condition for the exact imaginary quadratic family

For a fixed target G, mark each field with a surjection from its Sylow
subgroup onto G. The kernel contributes a polynomial in the size of its
p-torsion. If the average of each such polynomial per field tends to one,
the proportion of fields with Sylow subgroup isomorphic to G has the
Cohen–Lenstra limit.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

private abbrev Sample (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance criterionSquarefree {X : ℕ} (d : Sample X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance criterionNeOne {X : ℕ} (d : Sample X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private noncomputable abbrev fieldSylow (p : ℕ) {X : ℕ} (d : Sample X) :
    Sylow p (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))) := default

private abbrev Epi (A G : Type*) [Group A] [Group G] :=
  {f : A →* G // Function.Surjective f}

local instance criterionFiniteHom {A G : Type*} [Group A] [Group G] [Finite A] [Finite G] :
    Finite (A →* G) :=
  Finite.of_injective (fun f : A →* G => (f : A → G)) DFunLike.coe_injective

private noncomputable abbrev epiFintype {A G : Type*} [Group A] [Group G] [Finite A] [Finite G] :
    Fintype (Epi A G) := Fintype.ofFinite _

attribute [local instance] epiFintype

private abbrev Mark (p : ℕ) (G : Type*) [CommGroup G] (X : ℕ) :=
  Σ d : Sample X, Epi (fieldSylow p d) G

private noncomputable def kernelT (p : ℕ) {G : Type*} [CommGroup G] {X : ℕ}
    (mark : Mark p G X) : ℝ :=
  Nat.card (powMonoidHom p : mark.2.val.ker →* mark.2.val.ker).ker

/-- Sum one term for each marked field, and normalize by the number of fields. -/
noncomputable def quadraticMarkedMoment (p : ℕ) (G : Type*) [CommGroup G] [Finite G]
    (k X : ℕ) : ℝ :=
  (∑ mark : Mark p G X, momentFactor p k (kernelT p mark)) / (imagQuadRadicandsUpTo X).card

/-- At degree zero the field average counts every surjection once. -/
theorem quadraticMarkedMoment_zero (p : ℕ) (G : Type*) [CommGroup G] [Finite G] (X : ℕ) :
    quadraticMarkedMoment p G 0 X =
      (∑ d : ↥(imagQuadRadicandsUpTo X),
        (Nat.card {f : fieldSylow p d →* G // Function.Surjective f} : ℝ)) /
      (imagQuadRadicandsUpTo X).card := by
  classical
  unfold quadraticMarkedMoment
  rw [Fintype.sum_sigma]
  simp [momentFactor, Nat.card_eq_fintype_card]

private lemma card_iso {A G : Type*} [Group A] [Group G] :
    (Nat.card (A ≃* G) : ℝ) =
      (if Nonempty (A ≃* G) then 1 else 0) * (Nat.card (G ≃* G) : ℝ) := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    let tr : (A ≃* G) ≃ (G ≃* G) :=
      { toFun := fun f => e.symm.trans f
        invFun := fun g => e.trans g
        left_inv := fun f => MulEquiv.ext (fun x => by simp)
        right_inv := fun g => MulEquiv.ext (fun x => by simp) }
    rw [one_mul, Nat.card_congr tr]
  · let : IsEmpty (A ≃* G) := ⟨fun e => h ⟨e⟩⟩
    simp

private lemma iso_iff (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G]
    {X : ℕ} (d : Sample X) :
    Nonempty (fieldSylow p d ≃* G) ↔ HasQuadPSylowIso p G (d : ℤ) := by
  constructor
  · intro h
    exact ⟨Fact.out, Fact.out, fieldSylow p d, h⟩
  · rintro ⟨_, _, P, ⟨e⟩⟩
    exact ⟨((fieldSylow p d).equiv P).trans e⟩

private lemma sum_iso (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] (X : ℕ) :
    (∑ d : Sample X, (Nat.card (fieldSylow p d ≃* G) : ℝ)) =
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) *
        (Nat.card (G ≃* G) : ℝ) := by
  classical
  have hterm (d : Sample X) : (Nat.card (fieldSylow p d ≃* G) : ℝ) =
      (if HasQuadPSylowIso p G (d : ℤ) then 1 else 0) * (Nat.card (G ≃* G) : ℝ) := by
    rw [card_iso (A := fieldSylow p d) (G := G), iso_iff p G d]
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_boole, Finset.univ_eq_attach]
  have hc := congrArg Finset.card
    (Finset.filter_attach (HasQuadPSylowIso p G) (imagQuadRadicandsUpTo X))
  simp only [Finset.card_map, Finset.card_attach] at hc
  rw [hc]

/-- This implication uses the exact sample, event and weight of the site's
conjecture. The field-average hypotheses remain arithmetic questions. -/
theorem quadratic_limit_of_marked_moments (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (G : Type*) [CommGroup G] [Fintype G]
    (moments : ∀ k, Tendsto (quadraticMarkedMoment p G k) atTop (nhds 1)) :
    Tendsto (fun X =>
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 G)) := by
  classical
  let N (X : ℕ) : ℝ := (imagQuadRadicandsUpTo X).card
  let f (X : ℕ) : ℝ := (∑ d : Sample X, (Nat.card (fieldSylow p d ≃* G) : ℝ)) / N X
  let S (X : ℕ) := (Finset.univ : Finset (Mark p G X))
  let t (X : ℕ) := @kernelT p G _ X
  have bounds m X :
      (∑ i ∈ S X, kernelWeight p (2*m+1) (t X i)) / N X ≤ f X ∧
      f X ≤ (∑ i ∈ S X, kernelWeight p (2*m) (t X i)) / N X := by
    have h d := @surjection_sieve (fieldSylow p (X := X) d) G _ _ _ _ p m _ (fieldSylow p d).isPGroup'
    have hn : 0 ≤ N X := by dsimp [N]; positivity
    dsimp only [f, S, t]
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => (h d).1) hn,
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => (h d).2) hn⟩
  have H := limit_of_marked_moments S t N f p _ bounds moments (alternating_mass_limit p hp)
  let a : ℝ := Nat.card (G ≃* G)
  have ha : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (Nat.card_pos (α := G ≃* G)).ne'
  have hdiv (X : ℕ) : f X / a =
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) / N X := by
    dsimp only [f]
    rw [sum_iso]
    change _ * a / N X / a = _
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ ha]
  simpa only [hdiv, N, a, cohenLenstraWeight, Nat.add_zero, pow_zero, one_mul,
    zpow_neg, zpow_natCast, inv_pow] using H.div_const a

end Syxtek.CohenLenstra
