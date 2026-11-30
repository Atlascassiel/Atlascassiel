import Mathlib

/-! # Recovering the first cubic ranks from one- and two-prime success rates -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

def cubicTameRate (r : ℕ) : ℚ := if r=0 then 2/3 else if r=1 then 4/9 else 0

theorem cubic_tame_indicators (r : ℕ) :
    (if r=0 then (1:ℚ) else 0) = 27/4*(cubicTameRate r)^2-3*cubicTameRate r ∧
    (if r=1 then (1:ℚ) else 0) = 27/4*cubicTameRate r-81/8*(cubicTameRate r)^2 := by
  rcases r with _ | r
  · norm_num [cubicTameRate]
  rcases r with _ | r <;> norm_num [cubicTameRate]

theorem cubic_tame_first_boundary {ι : Type*} (s : Finset ι) (rank : ι → ℕ) :
    (∑ i ∈ s, if rank i=1 then (1:ℚ) else 0) -
      3/4*(∑ i ∈ s, if rank i=0 then (1:ℚ) else 0) =
    9*(∑ i ∈ s, cubicTameRate (rank i))-243/16*(∑ i ∈ s, (cubicTameRate (rank i))^2) := by
  classical
  simp_rw [(cubic_tame_indicators _).1, (cubic_tame_indicators _).2]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Counting each shared ordinary cubic field just once improves the simultaneous
nonvanishing lower bound even when a discriminant has repeated witnesses. -/
theorem shared_cubic_witness_bound (m n common : ℕ) (hm : common ≤ m) (hn : common ≤ n) :
    1 - (m : ℤ) - (n : ℤ) + (common : ℤ) ≤
      (if m+n=0 then (1:ℤ) else 0) := by
  split_ifs <;> omega

theorem one_sided_secondary_factor (z : ℝ) (hz : 0 ≤ z) (h1 : z < 1) :
    let a := (1+z)^3/6
    let c := (1+z^3)/3
    (a+z*(1+z)/3)/(a+c)=(1+4*z+z^2)/(3*(1+z^2)) ∧
      (a+z*(1+z)/3)/(a+c)<1 := by
  dsimp
  have pos : 0 < (1+z)^3/6+(1+z^3)/3 := by positivity
  constructor
  · field_simp
    ring
  · apply (div_lt_one pos).mpr
    have h := mul_pos (show 0 < 1+z by linarith) (sq_pos_of_pos (sub_pos.mpr h1))
    nlinarith

end Syxtek.CohenLenstra
