import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Lattice bounds by Syxtek (Atlascassiel) with Codex, from Left to Solve Activity. -/

-- uses note #2467465 (TightLattice)
namespace Syxtek.TightLattice

theorem real_width (x y : ℝ) :
    |x-y| * (x^2+y^2) ≤ 2 * |x^3-y^3| := by
  rw [show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring, abs_mul]
  have h : x^2+y^2 ≤ 2 * |x^2+x*y+y^2| := by
    nlinarith [sq_nonneg (x+y), le_abs_self (x^2+x*y+y^2)]
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))]

theorem complex_width (x y : ℝ) (h : 3*y^2 ≤ x^2) :
    2 * |y| * (x^2+y^2) ≤ |3*x^2*y-y^3| := by
  rw [show 3*x^2*y-y^3 = y*(3*x^2-y^2) by ring, abs_mul]
  have hn : 2*(x^2+y^2) ≤ |3*x^2-y^2| := by
    linarith [le_abs_self (3*x^2-y^2)]
  linarith [mul_le_mul_of_nonneg_left hn (abs_nonneg y)]

theorem split_congruence (a b f q y : ℤ) (hn : a*b = y^3)
    (hc : a-b = f*q) : a*f ∣ y^3-a^2 := by
  refine ⟨-q, ?_⟩
  rw [← hn]
  linear_combination -a * hc

theorem excess (h l : ℕ) (hl : l ≤ h) :
    2*(h-l) ≤ min (3*(h-l)) (2*h-l) := by omega

theorem reduce (A B C d e g u v w t : ℤ) :
    (A*u^2)*(g*v*w)^3+(B*v^2)*(e*u*w)^3+(C*w^2)*(d*u*v)^3-
      3*t*(g*v*w)*(e*u*w)*(d*u*v) =
    (u*v*w)^2*(A*g^3*v*w+B*e^3*u*w+C*d^3*u*v-3*t*d*e*g) := by ring

theorem conductor (c k j : ℕ) (h : 2*c ≤ 3*k) :
    j ≤ k + (j-c) + j/3 := by omega

theorem disjoint (a b s i j R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hij : i+1 ≤ j) (hs : 2*R < s) : a+i*s ≠ b+j*s := by
  have hn := (abs_nonneg a).trans ha
  have hp : 0 ≤ s := by linarith
  nlinarith [(abs_le.mp ha).2, (abs_le.mp hb).1]

theorem absorb (U V c : ℝ) (hc : c ≤ 1/2) (hv : 0 ≤ V)
    (hu : U = 0 ∨ 1 ≤ U) (bound : U ≤ c*(1+V)) : U ≤ V := by
  rcases hu with h | h
  · simpa [h] using hv
  · nlinarith

end Syxtek.TightLattice

-- uses note #2468883 (PlaneContent)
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

-- uses note #2469217 (RadicalWeight)
namespace Syxtek.PlaneContent

theorem prime_once (j : ℕ) (hj : 1 ≤ j) :
    12*(j/3) + 3 + 5 + 2*(j-1) ≤ 8*j := by omega

theorem full_power (j : ℕ) (hj : 1 ≤ j) :
    15*(j/3) + 3*j + 6 + 2*(j-3) ≤ 10*j := by omega

end Syxtek.PlaneContent
