import CohenLenstra.ThreeTorsionLimit

/-!
# A bound for the trivial 3-Sylow group from one relative frequency

Each group with nine or more elements killed by three contributes at
least six to the excess above three. A relative count for just one such
group improves the lower density bound for the trivial group.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

private abbrev Fields (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance rankBoundsSquarefree {X : ℕ} (d : Fields X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance rankBoundsNeOne {X : ℕ} (d : Fields X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev Cl {X : ℕ} (d : Fields X) :=
  ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

private noncomputable abbrev killed (A : Type*) [CommGroup A] :=
  Nat.card (powMonoidHom 3 : A →* A).ker

private lemma killed_of_iso (G : Type*) [CommGroup G] {X : ℕ} (d : Fields X)
    (hd : HasQuadPSylowIso 3 G (d : ℤ)) : killed (Cl d) = killed G := by
  obtain ⟨_, _, P, ⟨e⟩⟩ := hd
  apply (torsion_card_sylow 3 P).trans
  apply Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun x => ?_))
  change x^3 = 1 ↔ (e x)^3 = 1
  rw [← map_pow, e.map_eq_one_iff]

theorem three_excess_from_type (G : Type*) [CommGroup G] (hG : 9 ≤ killed G) (X : ℕ) :
    6 * ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 G)).card ≤ threeExcessSum X := by
  classical
  have hc := congrArg Finset.card
    (Finset.filter_attach (HasQuadPSylowIso 3 G) (imagQuadRadicandsUpTo X))
  simp only [Finset.card_map, Finset.card_attach] at hc
  have hsum : (∑ d : Fields X, if HasQuadPSylowIso 3 G (d : ℤ) then 6 else 0) =
      6 * ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 G)).card := by
    rw [Finset.sum_ite]
    simp [Finset.univ_eq_attach, hc, mul_comm]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : HasQuadPSylowIso 3 G (d : ℤ)
  · rw [if_pos hd]
    change 6 ≤ killed (Cl d) - 3
    rw [killed_of_iso G d hd]
    omega
  · simp [hd]

/-- The split group of order nine. -/
abbrev SplitNine := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)

private lemma splitNine_killed : killed SplitNine = 9 := by
  have h (x : Multiplicative (ZMod 3)) : x^3=1 := by
    simpa [Nat.card_eq_fintype_card] using (pow_card_eq_one' (x := x))
  have hker : (powMonoidHom 3 : SplitNine →* SplitNine).ker = ⊤ := by
    apply top_unique
    intro x _
    exact Prod.ext (h x.1) (h x.2)
  simp [killed, hker, SplitNine, Nat.card_eq_fintype_card]

noncomputable def splitNineCount (X : ℕ) : ℕ :=
  ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 SplitNine)).card

/-- A single open arithmetic input suffices to raise the lower bound from
one half to eight fifteenths. No existence assumption on the trivial-group
density is used here. -/
theorem trivial_three_lower_of_split_nine_relative
    (hDH : Tendsto (fun X => (threeTorsionSum X : ℝ) / (imagQuadRadicandsUpTo X).card)
      atTop (nhds 2))
    (ratio : Tendsto (fun X => (splitNineCount X : ℝ) / (imagQuadRadicandsUpTo X).card -
      ((trivialCount X : ℝ) / (imagQuadRadicandsUpTo X).card) / 48) atTop (nhds 0)) :
    ∀ c : ℝ, c < 8/15 → ∀ᶠ X in atTop,
      c < (trivialCount X : ℝ) / (imagQuadRadicandsUpTo X).card := by
  let N (X : ℕ) : ℝ := (imagQuadRadicandsUpTo X).card
  let T (X : ℕ) := (threeTorsionSum X : ℝ) / N X
  let f (X : ℕ) := (trivialCount X : ℝ) / N X
  let g (X : ℕ) := (splitNineCount X : ℝ) / N X
  change Tendsto T atTop (nhds 2) at hDH
  change Tendsto (fun X => g X - f X/48) atTop (nhds 0) at ratio
  have pos := (tendsto_order.1 hDH).1 1 (by norm_num)
  have finiteBound : ∀ᶠ X in atTop, 3-T X+6*(g X-f X/48) ≤ (15/8)*f X := by
    filter_upwards [pos] with X hp
    have hn : 0 < N X := by
      have : 0 ≤ N X := by dsimp [N]; positivity
      rcases this.eq_or_lt with h | h
      · simp [T, ← h] at hp
        linarith
      · exact h
    have H : (threeTorsionSum X : ℝ) + 2*(trivialCount X : ℝ) =
        3*N X + (threeExcessSum X : ℝ) := by
      dsimp only [N]
      exact_mod_cast three_discriminant_identity X
    have L : 6*(splitNineCount X : ℝ) ≤ (threeExcessSum X : ℝ) := by
      exact_mod_cast three_excess_from_type SplitNine (by rw [splitNine_killed]) X
    dsimp only [T, g, f]
    field_simp [hn.ne']
    nlinarith
  have lim : Tendsto (fun X => 3-T X+6*(g X-f X/48)) atTop (nhds 1) := by
    convert (hDH.const_sub 3).add (ratio.const_mul 6) using 1
    norm_num
  intro c hc
  have hlim := (tendsto_order.1 lim).1 ((15/8)*c) (by linarith)
  filter_upwards [hlim, finiteBound] with X h1 h2
  change c < f X
  linarith

end Syxtek.CohenLenstra
