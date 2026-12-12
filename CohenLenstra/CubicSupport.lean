import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! A cubic divisibility criterion for the local sum at odd prime powers. -/

lemma syxtek_cubic_support (a b c v x y z m d : ℤ) (hu : IsCoprime m (v*x*y*z)) (hm : m ∣ a*b*c-v^3) (hd : m ∣ d^2) (hx : d ∣ a*x^2-v*y*z) (hy : d ∣ b*y^2-v*x*z) (hz : d ∣ c*z^2-v*x*y) : m ∣ a*x^3+b*y^3+c*z^3-3*v*x*y*z := by
  let t := v*x*y*z
  obtain ⟨i, hi⟩ : d ∣ a*x^3-t := by
    rw [show a*x^3-t = (a*x^2-v*y*z)*x by unfold t; ring]
    exact dvd_mul_of_dvd_left hx x
  obtain ⟨j, hj⟩ : d ∣ b*y^3-t := by
    rw [show b*y^3-t = (b*y^2-v*x*z)*y by unfold t; ring]
    exact dvd_mul_of_dvd_left hy y
  obtain ⟨k, hk⟩ : d ∣ c*z^3-t := by
    rw [show c*z^3-t = (c*z^2-v*x*y)*z by unfold t; ring]
    exact dvd_mul_of_dvd_left hz z
  have h : m ∣ (a*x^3)*(b*y^3)*(c*z^3)-t^3 := by
    rw [show (a*x^3)*(b*y^3)*(c*z^3)-t^3 =
      (a*b*c-v^3)*(x*y*z)^3 by unfold t; ring]
    exact dvd_mul_of_dvd_left hm _
  apply hu.dvd_of_dvd_mul_left
  apply hu.dvd_of_dvd_mul_left
  change m ∣ t*(t*(a*x^3+b*y^3+c*z^3-3*v*x*y*z))
  rw [show 3*v*x*y*z=3*t by unfold t; ring]
  rw [sub_eq_iff_eq_add.mp hi, sub_eq_iff_eq_add.mp hj, sub_eq_iff_eq_add.mp hk] at h ⊢
  have e : t*(t*((d*i+t)+(d*j+t)+(d*k+t)-3*t)) =
      ((d*i+t)*(d*j+t)*(d*k+t)-t^3)-d^2*(t*(i*j+j*k+k*i)+d*i*j*k) := by ring
  rw [e]
  exact dvd_sub h (dvd_mul_of_dvd_left hd _)

#print axioms syxtek_cubic_support
