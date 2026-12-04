module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Logic.Equiv.Basic

/-! Restriction to a subgroup containing all squares preserves maps to targets of odd exponent. -/

public section

namespace CohenLenstraWork.OddTargetRestriction

variable {G B : Type*} [CommGroup G] [CommGroup B]

/-- The square map is inverted by the (m+1)-st power if 2m+1 annihilates the group. -/
theorem undo_square {m : ℕ} (kill : ∀ z : B, z^(2*m+1)=1) (z : B) :
    (z^2)^(m+1)=z := by
  rw [← pow_mul,show 2*(m+1)=(2*m+1)+1 by omega,pow_succ,kill,one_mul]

private def squareMap (H : Subgroup G) (squares : ∀ x : G, x^2 ∈ H) : G →* H where
  toFun x := ⟨x^2,squares x⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow x y 2)

/-- Every homomorphism on H has exactly one extension to G. -/
def restrictionEquiv (H : Subgroup G) (squares : ∀ x : G, x^2 ∈ H)
    (m : ℕ) (kill : ∀ z : B, z^(2*m+1)=1) : (G →* B) ≃ (H →* B) where
  toFun f := f.comp H.subtype
  invFun f := (powMonoidHom (m+1)).comp (f.comp (squareMap H squares))
  left_inv f := by
    ext x
    change (f (x^2))^(m+1)=f x
    rw [map_pow,undo_square kill]
  right_inv f := by
    ext x
    change (f (x^2))^(m+1)=f x
    rw [map_pow,undo_square kill]

/-- Restricting to H preserves surjectivity onto a target of odd exponent. -/
theorem restriction_surjective_iff (H : Subgroup G) (squares : ∀ x : G, x^2 ∈ H)
    (m : ℕ) (kill : ∀ z : B, z^(2*m+1)=1) (f : G →* B) :
    Function.Surjective (f.comp H.subtype) ↔ Function.Surjective f := by
  constructor
  · intro onto z
    obtain ⟨x,hx⟩ := onto z
    exact ⟨x.val,hx⟩
  · intro onto z
    obtain ⟨x,hx⟩ := onto (z^(m+1))
    refine ⟨⟨x^2,squares x⟩,?_⟩
    change f (x^2)=z
    rw [map_pow,hx,← pow_mul,Nat.mul_comm,pow_mul,undo_square kill]

/-- Restriction induces a bijection even after retaining only the surjective maps. -/
def surjectionEquiv (H : Subgroup G) (squares : ∀ x : G, x^2 ∈ H)
    (m : ℕ) (kill : ∀ z : B, z^(2*m+1)=1) :
    {f : G →* B // Function.Surjective f} ≃ {f : H →* B // Function.Surjective f} :=
  (restrictionEquiv H squares m kill).subtypeEquiv fun f =>
    (restriction_surjective_iff H squares m kill f).symm

theorem odd_surjection_count (H : Subgroup G) (squares : ∀ x : G, x^2 ∈ H)
    (m : ℕ) (kill : ∀ z : B, z^(2*m+1)=1) :
    Nat.card {f : G →* B // Function.Surjective f} =
      Nat.card {f : H →* B // Function.Surjective f} :=
  Nat.card_congr (surjectionEquiv H squares m kill)

end CohenLenstraWork.OddTargetRestriction
