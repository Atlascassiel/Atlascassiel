import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Three unit equations reduced to one product and one cube at nested precisions. -/
namespace Syxtek.SubgroupCount

variable {G H J : Type*} [CommGroup G] [CommGroup H] [CommGroup J]

def productCoordinates (G : Type*) [CommGroup G] : G × G ≃ G × G where
  toFun p := (p.1, p.1*p.2)
  invFun p := (p.1, p.2/p.1)
  left_inv := by
    rintro ⟨u,v⟩
    simp
  right_inv := by
    rintro ⟨u,v⟩
    simp

theorem product_rows (x y z : G) :
    y*z/x^2 * (z*x/y^2) * (x*y/z^2) = 1 := by
  simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
  calc
    _ = (x*x⁻¹)*(x*x⁻¹)*(y*y⁻¹)*(y*y⁻¹)*(z*z⁻¹)*(z*z⁻¹) := by ac_rfl
    _ = 1 := by simp

theorem quotient (x y z : G) :
    (y*z/x^2) / (z*x/y^2) = (y/x)^3 := by
  simp only [div_eq_mul_inv, pow_succ, pow_zero, one_mul, mul_inv_rev, inv_inv]
  calc
    _ = (y*y*y)*(x⁻¹*x⁻¹*x⁻¹)*(z*z⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, mul_one]; ac_rfl

theorem three_rows (f : G →* H) (g : H →* J) (A : G) (B : H) (C : J)
    (r s t : G) (hp : r*s*t = 1) :
    (r = A ∧ f s = B ∧ g (f t) = C) ↔
    (r = A ∧ f (r/s) = f A/B ∧ g (f A)*g B*C = 1) := by
  have h : g (f r)*g (f s)*g (f t) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hp, map_one, map_one]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl, map_div f r s, h⟩
  · rintro ⟨rfl,hs,ht⟩
    rw [map_div] at hs
    have e : f s = B := by
      simpa [div_eq_mul_inv] using hs
    rw [← e] at ht
    exact ⟨rfl, e, mul_left_cancel (h.trans ht.symm)⟩

theorem mixed (f : G →* H) (g : H →* J) (A : G) (B : H) (C : J) (y z : G) :
    (y*z = A ∧ f (z/y^2) = B ∧ g (f (y/z^2)) = C) ↔
    (y*z = A ∧ (f y)^3 = f A/B ∧ g (f A)*g B*C = 1) := by
  have h := three_rows f g A B C (y*z/1^2) (z*1/y^2) (1*y/z^2) (product_rows 1 y z)
  rw [quotient, map_pow] at h
  simpa using h

end Syxtek.SubgroupCount
