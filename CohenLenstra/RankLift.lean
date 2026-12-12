import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! A second cubic direction at primes of the common divisor.
The field, ideal and sieve arguments are given in RankLift.md. -/
namespace Syxtek.RankLift

section
variable {R : Type*} [CommRing R]

theorem square_label (u y z a b : R)
    (h : a*z = u*b) (hb : u*y*b^2 = z^2) :
    (a^2*y)*z^2 = u*z^2 := by
  calc
    _ = (a*z)^2*y := by ring
    _ = u*(u*y*b^2) := by rw [h]; ring
    _ = _ := by rw [hb]

theorem product_label (u y z a b r s t : R)
    (ha : a*z = u*t) (hb : b*y = u*s)
    (hu : u^2 = y*z*r^2) (hr : r*s*t = 1) :
    a*b*(y*z) = r*(y*z) := by
  calc
    _ = (a*z)*(b*y) := by ring
    _ = u^2*(s*t) := by rw [ha,hb]; ring
    _ = r*(y*z)*(r*s*t) := by rw [hu]; ring
    _ = _ := by rw [hr,mul_one]

theorem cube_label (u y z a r s t : R)
    (ha : a*z = u*t) (he : a^2*y = u)
    (hu : u^2 = y*z*r^2) (hr : r*s*t = 1) :
    a^3*s*(y*z) = r*(y*z) := by
  calc
    _ = (a^2*y)*(a*z)*s := by ring
    _ = r*(y*z)*(r*s*t) := by rw [he,ha,← mul_assoc u u,← sq u,hu]; ring
    _ = _ := by rw [hr,mul_one]

theorem compatible (a b v L K : R) (h : v*L*K = a) (hc : b*L^3 = a) :
    L*(v*K-b*L^2) = 0 := by
  calc
    _ = v*L*K-b*L^3 := by ring
    _ = _ := by rw [h,hc,sub_self]

theorem some_difference (x y z : R) (h : x+y+z = 0)
    (ht : IsUnit (3 : R)) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    x ≠ y ∨ x ≠ z := by
  by_contra! e
  rw [← e.1, ← e.2] at h hn
  have h' : (3 : R)*x = 0 := by linear_combination h
  have hz : x = 0 := ht.mul_right_cancel (by simpa [mul_comm] using h')
  simp [hz] at hn

end

theorem lifted_product (x y z a b v L K m Y Z g M : ℤ)
    (h₁ : a*y*z-v*x^2 = m*Y)
    (h₂ : b*x*z-v*y^2 = m*Z)
    (hg : g ∣ Y-L^2*Z) (hm : M ∣ m)
    (ha : M ∣ a-v*L*K) (hb : M ∣ v*K-b*L^2)
    (hz : g ∣ z) :
    M*g ∣ v*(x-L*y)*(x+L*y+K*z) := by
  have eq : v*(x-L*y)*(x+L*y+K*z) =
      -m*(Y-L^2*Z) + (a-v*L*K)*z*y + (v*K-b*L^2)*z*x := by
    linear_combination -h₁ + L^2*h₂
  rw [eq]
  exact dvd_add (dvd_add (mul_dvd_mul (dvd_neg.mpr hm) hg)
    (dvd_mul_of_dvd_left (mul_dvd_mul ha hz) y))
    (dvd_mul_of_dvd_left (mul_dvd_mul hb hz) x)

theorem cancel_difference (s v d t g M : ℤ) (hg : g ≠ 0)
    (ht : t = g*d) (hp : M*g ∣ v*t*s) (hu : IsCoprime M (v*d)) :
    M ∣ s := by
  obtain ⟨k,hk⟩ := hp
  have h : M ∣ v*d*s := by
    refine ⟨k,mul_right_cancel₀ hg ?_⟩
    rw [ht] at hk
    linear_combination hk
  obtain ⟨a,b,e⟩ := hu
  calc
    M ∣ a*M*s+b*(v*d*s) := dvd_add (dvd_mul_of_dvd_left (dvd_mul_left M a) s)
      (dvd_mul_of_dvd_right h b)
    _ = s := by linear_combination s*e

theorem index (g H l k A B M : ℤ) (h : M = g^2*H) :
    g*(M*(g*H)-0*(g*H*B)) - g*(l+H*A)*(0*(g*H)-0*0)
      + g*k*(0*(g*H*B)-M*0) = M^2 := by
  rw [h]
  ring

theorem row_condition (x y z g H l k t s r L K : ℤ)
    (hx : x = g*t) (hy : y = g*(l*t+H*s)) (hz : z = g*(k*t+H*r)) :
    x+L*y+K*z = g*((1+L*l+K*k)*t + H*(L*s+K*r)) := by
  rw [hx,hy,hz]
  ring

theorem solve_row (W L K A B t s r g : ℤ)
    (ha : g ∣ W+L*A) (hb : g ∣ K+L*B) (hs : g ∣ s-A*t-B*r) :
    g ∣ W*t+L*s+K*r := by
  rw [show W*t+L*s+K*r = (W+L*A)*t+(K+L*B)*r+L*(s-A*t-B*r) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha t) (dvd_mul_of_dvd_left hb r))
    (dvd_mul_of_dvd_right hs L)

theorem residual (M g L K x y z x' y' z' i a b c : ℤ) (h : M ≠ 0)
    (hx : g*(x'-i*x) = M*a) (hy : g*(y'-i*y) = M*b)
    (hz : g*(z'-i*z) = M*c)
    (hr : M ∣ x+L*y+K*z) (hs : M ∣ x'+L*y'+K*z') :
    g ∣ a+L*b+K*c := by
  obtain ⟨j,hj⟩ := hr
  obtain ⟨k,hk⟩ := hs
  refine ⟨k-i*j,mul_left_cancel₀ h ?_⟩
  linear_combination -hx - L*hy - K*hz + g*hk - g*i*hj

/-- One step of the cubic lift used to compute the extra row. -/
theorem hensel_step (a b x d h : ℤ)
    (hc : h ∣ d) (he : h^2 ∣ b*x^3-a+3*b*x^2*d) :
    h^2 ∣ b*(x+d)^3-a := by
  rw [show b*(x+d)^3-a = b*x^3-a+3*b*x^2*d+d^2*(3*b*x+b*d) by ring]
  exact dvd_add he (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc 2) _)

end Syxtek.RankLift
