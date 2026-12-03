import Mathlib

namespace Syxtek.CohenLenstra.GaussianMirror

theorem sextic_identity (s v : ℤ) :
    4*(s^2+4*s*v+13*v^2)^3 - 3*(s^3+8*s^2*v+26*s*v^2+52*v^3)^2 =
      s^6-56*s^3*v^3+676*v^6 := by ring

theorem integral_generator {K : Type*} [Field K] [CharZero K] (x a b : K)
    (hx : x^3 = 9*a*x+9*b) :
    (x^2/3)^3 - 6*a*(x^2/3)^2 + 9*a^2*(x^2/3) - 3*b^2 = 0 := by
  linear_combination (x^3 - 9*a*x + 9*b) / 27 * hx

theorem residue_readings_bijective : Function.Bijective
    (fun z : ZMod 3 × ZMod 3 => (-z.2, z.1 + z.2)) := by
  let inv := fun w : ZMod 3 × ZMod 3 => (w.1 + w.2, -w.1)
  apply Function.bijective_iff_has_inverse.mpr
  exact ⟨inv, fun z => by ext <;> simp [inv], fun w => by ext <;> simp [inv]⟩

theorem character_obstructs_cube {G : Type*} [AddCommGroup G]
    (f : G →+ ZMod 3) {x : G} (hx : f x ≠ 0) : ¬ ∃ y : G, 3 • y = x := by
  rintro ⟨y, rfl⟩
  apply hx
  rw [map_nsmul]
  generalize f y = t
  fin_cases t <;> decide

theorem lift_annihilates_torsion (z : ZMod 9) (hz : 3 • z = 0) : z.val % 3 = 0 := by
  revert hz
  fin_cases z <;> decide

theorem twenty_seven_dvd_card {G : Type*} [AddCommGroup G]
    (f : G →+ ZMod 3 × ZMod 3) (hf : Function.Surjective f)
    (x : f.ker) (hx : addOrderOf x = 3) : 27 ∣ Nat.card G := by
  have hd := addOrderOf_dvd_natCard x
  rw [hx] at hd
  have hq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup, hq, Nat.card_prod]
  simpa [Nat.card_eq_fintype_card] using Nat.mul_dvd_mul_left 9 hd

end Syxtek.CohenLenstra.GaussianMirror
