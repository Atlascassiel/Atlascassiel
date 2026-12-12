module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.OneDirection

variable {p : ℕ} [Fact p.Prime]

theorem cube_inverse (hp : p % 3 = 2) (x : ZMod p) :
    x ^ (3*((2*p-1)/3)) = x := by
  have h : 3*((2*p-1)/3) = p+(p-1) := by omega
  rw [h, pow_add, ZMod.pow_card]
  by_cases hx : x = 0
  · rw [hx, zero_mul]
  · rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]

theorem cube_injective (hp : p % 3 = 2) {x y : ZMod p} (h : x^3 = y^3) : x = y := by
  have h' := congrArg (fun t : ZMod p => t^((2*p-1)/3)) h
  simpa only [← pow_mul, cube_inverse hp] using h'

theorem cube_root (hp : p % 3 = 2) (a b : ZMod p) (ha : a ≠ 0) :
    a*((b/a)^((2*p-1)/3))^3 = b := by
  rw [← pow_mul, Nat.mul_comm _ 3, cube_inverse hp, mul_div_cancel₀ _ ha]

theorem compatibility (hp : p % 3 = 2) {a b c v l k : ZMod p}
    (hb : a*l^3 = b) (hc : a*k^3 = c) (hm : a*b*c = v^3) :
    a*l*k = v := by
  apply cube_injective hp
  calc
    (a*l*k)^3 = a*(a*l^3)*(a*k^3) := by ring
    _ = v^3 := by rw [hb, hc, hm]

theorem unique_slopes (hp : p % 3 = 2) {a b c v : ZMod p}
    (ha : a ≠ 0) (hm : a*b*c = v^3) :
    ∃! t : ZMod p × ZMod p, a*t.1^3 = b ∧ a*t.2^3 = c ∧ a*t.1*t.2 = v := by
  have h := cube_root hp a b ha
  have g := cube_root hp a c ha
  refine ⟨(_, _), ⟨h, g, compatibility hp h g hm⟩, ?_⟩
  intro t ht
  exact Prod.ext (cube_injective hp (mul_left_cancel₀ ha (ht.1.trans h.symm)))
    (cube_injective hp (mul_left_cancel₀ ha (ht.2.1.trans g.symm)))

theorem perpendicular {l k x y z : ZMod p} :
    x+l*y+k*z = 0 ↔ (x,y,z) = (-l*y-k*z,y,z) := by
  simp only [Prod.mk.injEq, and_true]
  constructor
  · intro h
    calc
      x = x+l*y+k*z-l*y-k*z := by ring
      _ = -l*y-k*z := by rw [h]; ring
  · intro h
    rw [h]
    ring

theorem collinear_det {F : Type*} [CommRing F]
    (a b c d e f x y z t : F) (h : d = t*a) (i : e = t*b) (j : f = t*c) :
    (a*e-b*d)*z+(b*f-c*e)*x+(c*d-a*f)*y = 0 := by
  rw [h, i, j]
  ring

theorem mean_correction {S : Type*} [CommRing S] (q T Z : S) :
    q^2*(T+(q^2+q)*Z)-(q^2+q+1)*T =
      q^2*(q^2+q)*Z-(q+1)*T := by ring

theorem content {q d D n : ℤ} (hq : q ≠ 0)
    (h : (q*d)^4*D = q^6*n) : q^2 ∣ d^4*D := by
  refine ⟨n, mul_left_cancel₀ (pow_ne_zero 4 hq) ?_⟩
  calc
    q^4*(d^4*D) = (q*d)^4*D := by ring
    _ = q^6*n := h
    _ = q^4*(q^2*n) := by ring

end Syxtek.CohenLenstra.OneDirection

#print axioms Syxtek.CohenLenstra.OneDirection.cube_inverse
#print axioms Syxtek.CohenLenstra.OneDirection.cube_injective
#print axioms Syxtek.CohenLenstra.OneDirection.cube_root
#print axioms Syxtek.CohenLenstra.OneDirection.compatibility
#print axioms Syxtek.CohenLenstra.OneDirection.unique_slopes
#print axioms Syxtek.CohenLenstra.OneDirection.perpendicular
#print axioms Syxtek.CohenLenstra.OneDirection.collinear_det
#print axioms Syxtek.CohenLenstra.OneDirection.mean_correction
#print axioms Syxtek.CohenLenstra.OneDirection.content
