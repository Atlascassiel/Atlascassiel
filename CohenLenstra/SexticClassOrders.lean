import Mathlib.Tactic

/-! Reading low quadratic 3-Sylow orders from a sextic class number.
The hypotheses record the class number and rank relations of Scholz and Gerth.
Syxtek (@Atlascassiel), working with Codex. -/

namespace Syxtek.CohenLenstra.SexticClassOrders

/-- Here r and v are the quadratic 3-rank and valuation. The cubic
and sextic class-number valuations are a and s. -/
theorem rank_from_sextic_order (r v a s : ℕ) (rv : r ≤ v) (ra : r ≤ a+1)
    (relation : s+1 = v+2*a) : 3*r ≤ s+3 := by omega

/-- For sextic valuations zero, one and two, the quadratic group is
cyclic of the uniquely determined order. -/
theorem first_three_cyclic (r v a s k : ℕ) (hk : k ≤ 2) (hr : 1 ≤ r)
    (rv : r ≤ v) (ra : r ≤ a+1) (cyclic : r=1 ↔ a=0) (relation : s+1=v+2*a) :
    s=k ↔ r=1 ∧ v=k+1 := by omega

/-- At the next sextic valuation a quadratic group of rank two can occur. -/
theorem fourth_boundary (r v a s : ℕ) (hr : 1 ≤ r) (rv : r ≤ v)
    (ra : r ≤ a+1) (cyclic : r=1 ↔ a=0) (relation : s+1=v+2*a) :
    s=3 ↔ (r=1 ∧ v=4) ∨ (r=2 ∧ v=2 ∧ a=1) := by omega

/-- Two ordinary class-number valuations detect the split group of order nine. -/
theorem split_nine (r v a s : ℕ) (hr : 1 ≤ r) (rv : r ≤ v)
    (cyclic : r=1 ↔ a=0) (relation : s+1=v+2*a) :
    (v=2 ∧ r=2) ↔ (0<a ∧ s=2*a+1) := by omega

end Syxtek.CohenLenstra.SexticClassOrders
