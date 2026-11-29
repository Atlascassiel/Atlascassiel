import CohenLenstra.CyclicQuotients
import CohenLenstra.MomentCriterion
import CohenLenstra.ThreeTorsionLimit

/-!
# The degree-zero input for a target of order three

The number of surjections onto a group of order three equals the size
of the 3-torsion minus one. Davenport–Heilbronn therefore supplies the
degree-zero arithmetic input of the exact criterion for this target.
-/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

private abbrev Fields (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance primeMomentSquarefree {X : ℕ} (d : Fields X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance primeMomentNeOne {X : ℕ} (d : Fields X) : Fact ((d : ℤ) ≠ 1) := by
  have hd := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

private abbrev Cl {X : ℕ} (d : Fields X) :=
  ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))

private noncomputable abbrev P {X : ℕ} (d : Fields X) : Sylow 3 (Cl d) := default

private noncomputable abbrev T {X : ℕ} (d : Fields X) : ℕ :=
  Nat.card (powMonoidHom 3 : Cl d →* Cl d).ker

theorem order_three_zero_moment (G : Type*) [CommGroup G] [Fintype G]
    (hG : Nat.card G = 3) (X : ℕ) :
    quadraticMarkedMoment 3 G 0 X =
      ((threeTorsionSum X : ℝ) - (imagQuadRadicandsUpTo X).card) /
      (imagQuadRadicandsUpTo X).card := by
  classical
  have term (d : Fields X) :
      (Nat.card {f : P d →* G // Function.Surjective f} : ℝ) = (T d : ℝ) - 1 := by
    rw [card_surjections_prime 3 (P d) G hG, ← torsion_card_sylow 3 (P d)]
    exact_mod_cast Nat.cast_sub (R := ℝ)
      (show 1 ≤ Nat.card (powMonoidHom 3 : Cl d →* Cl d).ker from Nat.card_pos)
  rw [quadraticMarkedMoment_zero]
  change (∑ d : Fields X, (Nat.card {f : P d →* G // Function.Surjective f} : ℝ)) / _ = _
  simp_rw [term]
  rw [Finset.sum_sub_distrib]
  simp [threeTorsionSum, T, Nat.cast_sum]

theorem order_three_remaining_moments (G : Type*) [CommGroup G] [Fintype G]
    (hG : Nat.card G = 3)
    (hDH : Tendsto (fun X => (threeTorsionSum X : ℝ) / (imagQuadRadicandsUpTo X).card)
      atTop (nhds 2))
    (higher : ∀ k, Tendsto (quadraticMarkedMoment 3 G (k+1)) atTop (nhds 1)) :
    Tendsto (fun X => (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 G)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight 3 0 G)) := by
  apply quadratic_limit_of_marked_moments 3 (by decide) G
  intro k
  cases k with
  | succ k => exact higher k
  | zero =>
    have pos := (tendsto_order.1 hDH).1 1 (by norm_num)
    have H := hDH.sub_const 1
    rw [show (2:ℝ)-1=1 by norm_num] at H
    apply H.congr'
    filter_upwards [pos] with X hX
    have hn : ((imagQuadRadicandsUpTo X).card : ℝ) ≠ 0 := by
      intro he
      norm_num [he] at hX
    simp [order_three_zero_moment G hG, sub_div, div_self hn]

end Syxtek.CohenLenstra
