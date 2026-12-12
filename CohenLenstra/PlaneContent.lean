import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! A common divisor of a dual vector and the plane it cuts out. -/

namespace Syxtek.PlaneContent

theorem multiple (a b L q : ℤ) (hc : IsCoprime a L) (hb : b ∣ L) :
    a*b ∣ L*q ↔ a ∣ q := by
  constructor
  · exact fun h => hc.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_right a b) h)
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hb
    exact ⟨i*j, by ring⟩

theorem plane (a l t u v w x y z : ℤ) (hc : IsCoprime a (u+l*v+t*w))
    (hy : a ∣ y-l*x) (hz : a ∣ z-t*x) (hp : u*x+v*y+w*z=0) :
    a ∣ x ∧ a ∣ y ∧ a ∣ z := by
  have hx : a ∣ x := by
    apply hc.dvd_of_dvd_mul_left
    rw [show (u+l*v+t*w)*x = -(v*(y-l*x)+w*(z-t*x)) by linear_combination hp]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hy v) (dvd_mul_of_dvd_right hz w))
  exact ⟨hx, by simpa using dvd_add hy (dvd_mul_of_dvd_right hx l),
    by simpa using dvd_add hz (dvd_mul_of_dvd_right hx t)⟩

theorem square (a b D F : ℤ) (ha : a ≠ 0) (hc : IsCoprime a b)
    (he : (a*b)^4*D=a^6*F) : a^2 ∣ D := by
  have hc' : IsCoprime (a^2) (b^4) := hc.pow
  apply hc'.dvd_of_dvd_mul_left
  refine ⟨F, mul_left_cancel₀ (pow_ne_zero 4 ha) ?_⟩
  linear_combination he

end Syxtek.PlaneContent
