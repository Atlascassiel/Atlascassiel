import Mathlib.Tactic

namespace Syxtek.CohenLenstra.LocalOddClassPairs

/-- The two normalized shifts have the same prescribed norm. -/
theorem shifted_norm_pair {R : Type*} [CommRing R] (v c : R) :
    (v-c)^2-(v-1)*(v-c^2)=(c-1)^2*v ∧
    (v+c)^2-(v-1)*(v-c^2)=(c+1)^2*v := by
  constructor <;> ring

/-- The normalized generators satisfy a rational linear relation. -/
theorem common_line {R : Type*} [CommRing R] (u w v c y : R)
    (h1 : (c-1)*u=y-v+c) (h2 : (c+1)*w=v+c-y) :
    (c-1)*u+(c+1)*w=2*c := by
  linear_combination h1+h2

/-- Expanding at the rational branch gives its leading unit for each local test. -/
theorem branch_expansion {R : Type*} [CommRing R] (v c : R) :
    (v-1)*(v-c^2)=(1-c^2)*(v-1)+(v-1)^2 := by
  ring

/-- At the tempting specialization x=2, the squareclass always collapses. -/
theorem collapsed_parameter {R : Type*} [CommRing R] (c : R) :
    (c-1)*(c-c^2) = -c*(c-1)^2 := by
  ring

/-- The second pair of fifth powers is equal and nontrivial. -/
theorem five_character_certificate :
    ((38 : ZMod 41)^8=1 ∧ (6 : ZMod 41)^8=10) ∧
    ((111 : ZMod 131)^26=61 ∧ (116 : ZMod 131)^26=61 ∧ (53 : ZMod 131)^3=61) := by
  decide

end Syxtek.CohenLenstra.LocalOddClassPairs
