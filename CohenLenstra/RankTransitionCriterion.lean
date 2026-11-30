import CohenLenstra.RankMass
import CohenLenstra.RankTransitions

/-! # The finite hypothesis of the rank-transition reduction -/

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

theorem exact_quadratic_of_rank_transitions
    (h1 : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H1)
    (h2 : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H2) :
    type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture :=
  OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.main
    h1 h2 finite_rank_transition_mass

end Syxtek.CohenLenstra
