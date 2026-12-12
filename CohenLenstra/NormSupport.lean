import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Cubic norm identities for the local frequency restriction. -/

namespace Syxtek.CubicNorm

variable {R : Type*} [CommRing R]

abbrev V (K : Type*) := K × K × K

def scale (d : R) (x : V R) : V R := (d*x.1,d*x.2.1,d*x.2.2)

def mul (b : R) (x y : V R) : V R :=
  (x.1*y.1+b*(x.2.1*y.2.2+x.2.2*y.2.1),
   x.1*y.2.1+x.2.1*y.1+b*x.2.2*y.2.2,
   x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)

def adj (b : R) (x : V R) : V R :=
  (x.1^2-b*x.2.1*x.2.2, b*x.2.2^2-x.1*x.2.1, x.2.1^2-x.1*x.2.2)

def norm (b : R) (x : V R) : R :=
  x.1^3+b*x.2.1^3+b^2*x.2.2^3-3*b*x.1*x.2.1*x.2.2

theorem transport (b : R) (x w : V R) :
    mul b w (adj b (mul b x w)) = scale (norm b w) (adj b x) := by
  simp only [mul, adj, scale, norm, Prod.mk.injEq]
  repeat' constructor
  all_goals ring

theorem carry (b m : R) (w z j : V R) :
    mul b w (adj b (scale m z)) = scale m (scale m (mul b w (adj b z))) ∧
    scale (norm b w) (scale m j) = scale m (scale (norm b w) j) := by
  simp only [scale, mul, adj, Prod.mk.injEq]
  repeat' constructor
  all_goals ring

theorem transfer [IsDomain R] (b m : R) (x w z j : V R) (hm : m ≠ 0)
    (hx : adj b x = scale m j) (hw : mul b x w = scale m z) :
    scale (norm b w) j = scale m (mul b w (adj b z)) := by
  have h := (transport b x w).symm
  rw [hx, hw, (carry b m w z j).1, (carry b m w z j).2] at h
  simpa only [scale, Prod.mk.injEq, mul_right_inj' hm] using h

theorem support [IsDomain R] (b m : R) (x w z j : V R) (hm : m ≠ 0)
    (hx : adj b x = scale m j) (hw : mul b x w = scale m z)
    (f : V R → R) (hf : ∀ a y, f (scale a y) = a * f y)
    (hj : IsCoprime m (f j)) : m ∣ norm b w := by
  have h := congrArg f (transfer b m x w z j hm hx hw)
  rw [hf, hf] at h
  exact hj.dvd_of_dvd_mul_right ⟨_, h⟩

theorem norm_prod (b : R) (x w : V R) :
    norm b (mul b x w) = norm b x * norm b w := by
  unfold mul norm
  ring

theorem norm_scale (b m : R) (z : V R) :
    norm b (scale m z) = m^2 * (m * norm b z) := by
  unfold scale norm
  ring

theorem support_norm [IsDomain R] (b m l : R) (x w z : V R) (hm : m ≠ 0)
    (hx : norm b x = m^2*l) (hw : mul b x w = scale m z)
    (hl : IsCoprime m l) : m ∣ norm b w := by
  have h := norm_prod b x w
  rw [hw, hx, norm_scale, mul_assoc (m^2) l] at h
  exact hl.dvd_of_dvd_mul_left ⟨norm b z, mul_left_cancel₀ (pow_ne_zero 2 hm) h.symm⟩

end Syxtek.CubicNorm

#print axioms Syxtek.CubicNorm.transport
#print axioms Syxtek.CubicNorm.carry
#print axioms Syxtek.CubicNorm.transfer
#print axioms Syxtek.CubicNorm.support
#print axioms Syxtek.CubicNorm.norm_prod
#print axioms Syxtek.CubicNorm.norm_scale
#print axioms Syxtek.CubicNorm.support_norm
