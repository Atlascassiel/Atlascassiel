import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Widths of cubic regions, exceptional loci and short dual vectors. -/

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
