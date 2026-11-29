import CohenLenstra.OrdinaryKernelAverage
import CohenLenstra.SylowQuotients
import CohenLenstra.FiniteLinearStatistics
import CohenLenstra.EulerMass
import CohenLenstra.OrdinaryMoments

/-!
# Uniform finite bounds on a Sylow isomorphism type

Express each kernel polynomial as an average of ordinary quotient counts.
The odd and even truncations bound the indicator for every finite abelian
source. Their coefficient masses tend to the Cohen–Lenstra weight.
-/

namespace Syxtek.CohenLenstra

open FiniteLinearStatistics ExtensionMarks CohenLenstraHeuristics Filter
open scoped BigOperators Classical

local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

noncomputable local instance {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Fintype (Onto A B) := Fintype.ofFinite _

private noncomputable def markedStat (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (k : ℕ) : Statistic := fun A _ _ =>
  let P : Sylow p A := default
  ∑ f : Onto P G, momentFactor p k (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker)

private theorem marked_represented (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (k : ℕ) : Represented p (markedStat p G k) 1 := by
  obtain ⟨I,inst,B,hpos,hB,ha⟩ := ordinary_kernel_average p G hg k
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨I,inst,B,fun _ => (Fintype.card I : ℝ)⁻¹,hB,?_,?_⟩
  · simp [nsmul_eq_mul,hn]
  · intro A _ _
    let P : Sylow p A := default
    have counts (i : I) : quotientCount A (B i) = (Nat.card (Onto P (B i)) : ℝ) := by
      have : Finite (B i) := (hB i).1
      change (Nat.card (Onto A (B i)) : ℝ) = _
      exact_mod_cast card_surjections_sylow p P (hB i).2
    change _ = ∑ f : Onto P G, momentFactor p k (Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker)
    simp_rw [counts]
    rw [← Finset.mul_sum,ha P,div_eq_mul_inv,mul_comm]

private noncomputable def sieveCoeff (p k : ℕ) : ℝ := (-1 : ℝ)^k / momentDenominator p k

private noncomputable def cutMass (p : ℕ) (G : Type) [CommGroup G] (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), sieveCoeff p k) / Nat.card (G ≃* G)

private noncomputable def cutStat (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (n : ℕ) : Statistic := fun A _ _ =>
  (∑ k ∈ Finset.range (n+1), sieveCoeff p k * markedStat p G k A) / Nat.card (G ≃* G)

private theorem cut_represented (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (n : ℕ) : Represented p (cutStat p G n) (cutMass p G n) := by
  let S (k : ℕ) : Statistic := fun A _ _ => sieveCoeff p k * markedStat p G k A
  have h (k : ℕ) : Represented p (S k) (sieveCoeff p k) := by
    simpa only [S,mul_one] using FiniteLinearStatistics.scale (marked_represented p G hg k) (sieveCoeff p k)
  have H := FiniteLinearStatistics.scale (rangeSum h (n+1)) (Nat.card (G ≃* G) : ℝ)⁻¹
  delta cutStat cutMass
  simpa only [S,div_eq_mul_inv,mul_comm] using H

private theorem cut_bounds (p m : ℕ) [Fact p.Prime] (G A : Type) [CommGroup G] [Finite G]
    [CommGroup A] [Finite A] :
    let event : ℝ := if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then 1 else 0
    cutStat p G (2*m+1) A ≤ event ∧ event ≤ cutStat p G (2*m) A := by
  classical
  let P : Sylow p A := default
  let t (f : Onto P G) : ℝ := Nat.card (powMonoidHom p : f.val.ker →* f.val.ker).ker
  let a : ℝ := Nat.card (G ≃* G)
  have hpos : 0 < a := by
    dsimp [a]
    exact_mod_cast (Nat.card_pos (α := G ≃* G))
  let event : ℝ := if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then 1 else 0
  have hi : (Nat.card (P ≃* G) : ℝ) = event * a := by
    by_cases he : ∃ Q : Sylow p A, Nonempty (Q ≃* G)
    · obtain ⟨Q,⟨e⟩⟩ := he
      let u := (P.equiv Q).trans e
      let v : (P ≃* G) ≃ (G ≃* G) :=
        { toFun := fun z => u.symm.trans z
          invFun := fun z => u.trans z
          left_inv := fun z => MulEquiv.ext (fun x => by simp)
          right_inv := fun z => MulEquiv.ext (fun x => by simp) }
      have hh : ∃ Q : Sylow p A, Nonempty (Q ≃* G) := ⟨Q,⟨e⟩⟩
      simp only [event,if_pos hh,one_mul,a,Nat.card_congr v]
    · have : IsEmpty (P ≃* G) := ⟨fun e => he ⟨P,⟨e⟩⟩⟩
      simp [event,he]
  have hcut (n : ℕ) : cutStat p G n A = (∑ f : Onto P G, kernelWeight p n (t f)) / a := by
    rw [sum_kernelWeight_expansion]
    rfl
  have h := surjection_sieve (A := P) (G := G) p m P.isPGroup'
  change (∑ f : Onto P G, kernelWeight p (2*m+1) (t f)) ≤ (Nat.card (P ≃* G) : ℝ) ∧
    (Nat.card (P ≃* G) : ℝ) ≤ ∑ f : Onto P G, kernelWeight p (2*m) (t f) at h
  rw [hi] at h
  change cutStat p G (2*m+1) A ≤ event ∧ event ≤ cutStat p G (2*m) A
  rw [hcut,hcut]
  exact ⟨(div_le_iff₀ hpos).mpr h.1,(le_div_iff₀ hpos).mpr h.2⟩

/-- The finite-group hypothesis in the second official reduction. -/
theorem finite_ordinary_bounds :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H2 := by
  classical
  intro p _ hp G _ _ hg ε hε
  let w := cohenLenstraWeight p 0 G
  have lim : Tendsto (cutMass p G) atTop (nhds w) := by
    have h := (alternating_mass_limit p hp).div_const (Nat.card (G ≃* G) : ℝ)
    delta cutMass
    simpa only [sieveCoeff,w,cohenLenstraWeight,Nat.add_zero,pow_zero,one_mul,
      zpow_neg,zpow_natCast,inv_pow] using h
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.1 ((tendsto_order.1 lim).1 (w-ε) (by linarith))
  obtain ⟨m₂,hm₂⟩ := eventually_atTop.1 ((tendsto_order.1 lim).2 (w+ε) (by linarith))
  let m := max m₁ m₂
  obtain ⟨n,B,l,u,hB,hl,hu,he⟩ := commonList
    (cut_represented p G hg (2*m+1)) (cut_represented p G hg (2*m))
  refine ⟨n,B,l,u,hB,?_,?_,?_⟩
  · rw [hl]
    exact hm₁ _ (by dsimp [m]; omega)
  · rw [hu]
    exact hm₂ _ (by dsimp [m]; omega)
  · intro A _ _
    have hb := cut_bounds p m G A
    have hh := he A
    simpa only [← hh.1,← hh.2,quotientCount] using hb

end Syxtek.CohenLenstra
