import QuadraticIdealLattice
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The index of a triangular ideal in an integral quadratic order

Reducing the second coordinate changes the first coordinate by the shear b.
Each residue class has one representative in the rectangle [0,r) × [0,c).
-/

namespace CohenLenstraWork.QuadraticIdealLattice

private theorem eq_of_dvd_sub {m x y : ℤ} (hx : 0 ≤ x) (hxm : x < m)
    (hy : 0 ≤ y) (hym : y < m) (h : m ∣ x-y) : x = y := by
  have hmod : y % m = x % m := Int.modEq_iff_dvd.mpr h
  simpa only [Int.emod_eq_of_lt hx hxm, Int.emod_eq_of_lt hy hym] using hmod.symm

theorem unique_representative {r b c x y x' y' : ℤ} (hc : 0 < c)
    (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < c)
    (hx' : 0 ≤ x' ∧ x' < r) (hy' : 0 ≤ y' ∧ y' < c)
    (h : member r b c (x-x') (y-y')) : x = x' ∧ y = y' := by
  obtain ⟨i,j,xx,yy⟩ := h
  have same_y := eq_of_dvd_sub hy.1 hy.2 hy'.1 hy'.2 (show c ∣ y-y' from ⟨j,yy⟩)
  rw [same_y, sub_self] at yy
  have j0 := (mul_eq_zero.mp yy.symm).resolve_left hc.ne'
  rw [j0,mul_zero,add_zero] at xx
  exact ⟨eq_of_dvd_sub hx.1 hx.2 hx'.1 hx'.2 ⟨i,xx⟩,same_y⟩

theorem reduce_to_rectangle (r b c x y : ℤ) :
    member r b c (x - ((x-b*(y/c))%r)) (y-y%c) := by
  refine ⟨(x-b*(y/c))/r,y/c,?_,?_⟩
  · linarith only [Int.emod_add_mul_ediv (x-b*(y/c)) r]
  · linarith only [Int.emod_add_mul_ediv y c]

/-- Every triangular ideal has index equal to the product of the positive
diagonal entries, for any value of the shear b. -/
theorem quotient_card (u v b : ℤ) (r c : ℕ) (hr : 0 < r) (hc : 0 < c)
    (closed : stable u v r b c) :
    Nat.card (QuadraticAlgebra ℤ (-v) u ⧸ asIdeal u v r b c closed) = r*c := by
  let I := asIdeal u v r b c closed
  let f (p : Fin r × Fin c) := Ideal.Quotient.mk I
    (⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ : QuadraticAlgebra ℤ (-v) u)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have xy := Ideal.Quotient.eq.mp h
    have pair := unique_representative (b := b) (r := (r : ℤ)) (c := (c : ℤ))
      (by exact_mod_cast hc)
      (x := (i.val : ℤ)) (y := (j.val : ℤ)) (x' := (k.val : ℤ)) (y' := (l.val : ℤ))
      ⟨by positivity, by exact_mod_cast i.isLt⟩ ⟨by positivity, by exact_mod_cast j.isLt⟩
      ⟨by positivity, by exact_mod_cast k.isLt⟩ ⟨by positivity, by exact_mod_cast l.isLt⟩ xy
    exact Prod.ext (Fin.ext (Int.ofNat_inj.mp pair.1)) (Fin.ext (Int.ofNat_inj.mp pair.2))
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
    let x := w.re
    let y := w.im
    let X := (x-b*(y/(c : ℤ)))%(r : ℤ)
    let Y := y%(c : ℤ)
    have rpos : (0 : ℤ) < r := by exact_mod_cast hr
    have cpos : (0 : ℤ) < c := by exact_mod_cast hc
    have hX : 0 ≤ X := Int.emod_nonneg _ rpos.ne'
    have hY : 0 ≤ Y := Int.emod_nonneg _ cpos.ne'
    refine ⟨(⟨X.toNat, (Int.toNat_lt hX).mpr (Int.emod_lt_of_pos _ rpos)⟩,
      ⟨Y.toNat, (Int.toNat_lt hY).mpr (Int.emod_lt_of_pos _ cpos)⟩),?_⟩
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    change member r b c (x-(X.toNat : ℤ)) (y-(Y.toNat : ℤ))
    rw [Int.toNat_of_nonneg hX, Int.toNat_of_nonneg hY]
    exact reduce_to_rectangle _ _ _ _ _
  simpa only [Nat.card_prod, Nat.card_fin] using
    (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

end CohenLenstraWork.QuadraticIdealLattice
