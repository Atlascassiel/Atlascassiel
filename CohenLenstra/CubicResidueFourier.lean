module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.CubicResidueFourier

/-- Pagano's good-prime equations in the affine chart [1:y:z]. -/
theorem local_direction_iff {K : Type*} [Field K] (v a b c y z : K)
    (hv : v ≠ 0) (ha : a ≠ 0) (hy : y ≠ 0) (hc : a*b*c = v^3) :
    (a*y*z = v ∧ b*z = v*y^2 ∧ c*y = v*z^2) ↔
      (a*y^3 = b ∧ z = v/(a*y)) := by
  constructor
  · rintro ⟨h₁, h₂, _⟩
    constructor
    · apply mul_left_cancel₀ hv
      linear_combination b * h₁ - a*y * h₂
    · apply (eq_div_iff (mul_ne_zero ha hy)).2
      linear_combination h₁
  · rintro ⟨h, rfl⟩
    rw [← h] at hc ⊢
    constructor
    · field_simp [ha, hy]
    constructor
    · field_simp [ha, hy]
    · field_simp [ha, hy]
      linear_combination hc

/-- Each eligible root corresponds to exactly one normalized projective direction. -/
def directionEquiv {K : Type*} [Field K] (v a b c : K)
    (hv : v ≠ 0) (ha : a ≠ 0) (hc : a*b*c = v^3) :
    {P : K × K // P.1 ≠ 0 ∧
      (a*P.1*P.2 = v ∧ b*P.2 = v*P.1^2 ∧ c*P.1 = v*P.2^2)} ≃
      {y : K // y ≠ 0 ∧ a*y^3 = b} where
  toFun P := ⟨P.val.1, P.property.1,
    ((local_direction_iff v a b c P.val.1 P.val.2 hv ha P.property.1 hc).mp P.property.2).1⟩
  invFun Y := ⟨(Y.val, v/(a*Y.val)), Y.property.1,
    (local_direction_iff v a b c Y.val (v/(a*Y.val)) hv ha Y.property.1 hc).mpr
      ⟨Y.property.2, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨y,z⟩, hy, hd⟩
    apply Subtype.ext
    exact Prod.ext rfl ((local_direction_iff v a b c y z hv ha hy hc).mp hd).2.symm
  right_inv := by intro Y; rfl

/-- Pull back the Laurent plane cubic to its Hesse cover. -/
theorem cubic_pullback {R : Type*} [CommRing R] (u w z t x y s : R) :
    u*(x^3)^2*y^3 + w*x^3*(y^3)^2 + t*x^3*y^3*(x*y*s) + z*(x*y*s)^3
      = (x*y)^3*(u*x^3 + w*y^3 + z*s^3 + t*x*y*s) := by ring

/-- The residual intersection of a line through the node is linear in its parameter. -/
theorem node_lines {R : Type*} [CommRing R] (s h : R) :
    (1+s)^2*(1+h*s)+(1+s)*(1+h*s)^2-3*(1+s)*(1+h*s)+1 =
      s^2*((1+h+h^2)+h*(1+h)*s) := by ring

def residues : List Nat := List.range 7
def units : List Nat := [1,2,3,4,5,6]

/-- The number of cube roots of b/a minus one, extended by zero at the axes. -/
def pair (a b : Nat) : Int :=
  if a%7 = 0 ∨ b%7 = 0 then 0 else
    (((units.filter (fun r => a*r^3%7 == b%7)).length : Int) - 1)

def boundary (v a b c : Nat) : Int :=
  if v%7 = 0 then
    (if c%7 = 0 then pair a b else 0) +
    (if b%7 = 0 then pair a c else 0) +
    (if a%7 = 0 then pair b c else 0)
  else 0

def completed (v a b c : Nat) : Int :=
  boundary v a b c +
    if v%7 ≠ 0 ∧ (a*b*c)%7 = v^3%7 then pair a b else 0

/-- Orbit representatives (1,x,y,1/(xy)). Fermat inversion uses exponent 5. -/
def torus : List (Nat × Nat × Nat × Int) := units.flatMap fun x =>
  units.map fun y => (x, y, (x*y)^5%7, pair x y)

def rawTransform (t u w z : Nat) : Int := 7 * (torus.map fun (x,y,s,f) =>
  if (t+u*x+w*y+z*s)%7 = 0 then f else 0).sum

def frequencyCheck (t u w z : Nat) : Bool :=
  rawTransform t u w z ==
    49*completed ((2*t)%7) u w z - 7*(pair u w + pair u z + pair w z)

def allTimes (u w z : Nat) : Bool := residues.all fun t => frequencyCheck t u w z

/-- One representative per nonzero frequency up to scaling, and the origin. -/
def sevenCheck : Bool :=
  (residues.all fun w => residues.all fun z => allTimes 1 w z) &&
  (residues.all fun z => allTimes 0 1 z) && allTimes 0 0 1 &&
  frequencyCheck 0 0 0 0 && frequencyCheck 1 0 0 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem seven_transform : sevenCheck = true := by decide +kernel

end Syxtek.CohenLenstra.CubicResidueFourier

#print axioms Syxtek.CohenLenstra.CubicResidueFourier.local_direction_iff
#print axioms Syxtek.CohenLenstra.CubicResidueFourier.directionEquiv
#print axioms Syxtek.CohenLenstra.CubicResidueFourier.cubic_pullback
#print axioms Syxtek.CohenLenstra.CubicResidueFourier.node_lines
#print axioms Syxtek.CohenLenstra.CubicResidueFourier.seven_transform
