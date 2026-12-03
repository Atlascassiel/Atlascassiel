import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.SexticTransferLaw

theorem mirror_identity {R : Type*} [CommRing R] (m n s v : R) :
    let c := m + n
    let b := m^2 + m*n + n^2
    4*(s^2 + c*s*v + b*v^2)^3 -
      3*(s^3 + 2*c*s^2*v + 2*b*s*v^2 + c*b*v^3)^2 =
      s^6 - 2*(m^3+n^3)*s^3*v^3 + (m^3-n^3)^2*v^6 := by
  dsimp
  ring

theorem specialized_orientation {R : Type*} [CommRing R] (m n l : R)
    (h : l^2 - (m+n)*l + (m^2+m*n+n^2) = 0) :
    (-l)^3 + 2*(m+n)*(-l)^2 + 2*(m^2+m*n+n^2)*(-l) +
      (m+n)*(m^2+m*n+n^2) = m*n*l := by
  linear_combination (m+n-l)*h

theorem specialized_constants {R : Type*} [CommRing R] (m n l : R)
    (h : l^2 - (m+n)*l + (m^2+m*n+n^2) = 0) :
    (-l)^3+n^3-m^3 = 2*n*(m^2+m*n+n^2)-m*n*l ∧
    (-l)^3-n^3+m^3 = 2*m*(m^2+m*n+n^2)-m*n*l := by
  constructor <;> linear_combination -(l+m+n)*h

theorem scaled_marked_cubic {R : Type*} [CommRing R] (k h s v t z : R) :
    (t*z)^3 - 3*(k*(t*s)*(t*v))*(t*z) - ((t*s)^3 + h*(t*v)^3) =
      t^3 * (z^3 - 3*k*s*v*z - (s^3 + h*v^3)) := by ring

theorem scaled_real_cubic {R : Type*} [CommRing R] (a b t z : R) :
    (t*z)^3 - 9*(t^2*a)*(t*z) - 9*(t^3*b) =
      t^3 * (z^3 - 9*a*z - 9*b) := by ring

theorem equal_translated_fibers {X A : Type*} [AddGroup A] (e : X ≃ X)
    (f : X → A) (u t : A) (h : ∀ x, f (e x) = f x + t) :
    Nat.card {x : X // f x = u} = Nat.card {x : X // f x = u + t} := by
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨e x, (h x).trans (congrArg (· + t) x.property)⟩
    invFun := fun y => ⟨e.symm y, by
      have he := h (e.symm y)
      rw [e.apply_symm_apply, y.property] at he
      exact add_right_cancel he.symm⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y) }

end Syxtek.CohenLenstra.SexticTransferLaw
