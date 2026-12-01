import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.FirstPrimeTwoPairs

theorem craig_mirror_traces (s y z : ℤ) :
    (s^3+y^3-z^3)^2-4*(s*y)^3 = (s^3-y^3+z^3)^2-4*(s*z)^3 ∧
    (s+y)^3-3*(s*y)*(s+y)-(s^3+y^3-z^3) = z^3 ∧
    (s+z)^3-3*(s*z)*(s+z)-(s^3-y^3+z^3) = y^3 := by
  constructor
  · ring
  · constructor <;> ring

theorem common_sextic (s v : ℤ) :
    (s^3-26*v^3)^2-4*(s*v)^3 = s^6-56*s^3*v^3+676*v^6 ∧
    (s^3+26*v^3)^2-4*(3*s*v)^3 = s^6-56*s^3*v^3+676*v^6 := by
  constructor <;> ring

theorem index_translates (s v : ℤ) :
    (s+v)^3-3*(s*v)*(s+v)-(s^3-26*v^3) = (3*v)^3 ∧
    (s+3*v)^3-3*(3*s*v)*(s+3*v)-(s^3+26*v^3) = v^3 := by
  constructor <;> ring

theorem integral_square_identity (w r a k : ℤ) :
    (w^2)^3-3*(r^2+2*a)*(w^2)^2+9*((r^2-a)^2-18*r*k)*w^2-729*k^2 =
      (w^3+3*r*w^2+3*(r^2-a)*w+27*k)*
      (w^3-3*r*w^2+3*(r^2-a)*w-27*k) := by ring

theorem four_lines_at_two : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
    (a+b = 0 ∧ a-b ≠ 0) ∨ (a+b ≠ 0 ∧ a-b = 0) := by decide

theorem splitting_at_five : (∀ x : ZMod 5, x^3+3*x+3 ≠ 0) ∧
    (∀ x : ZMod 5, x^3-x = 0 ↔ x=0 ∨ x=1 ∨ x=4) := by decide

end Syxtek.CohenLenstra.FirstPrimeTwoPairs
