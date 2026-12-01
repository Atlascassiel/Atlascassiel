import Mathlib.Tactic.Ring

/-! Rational lines of equal-discriminant binary cubics. -/
namespace Syxtek.CohenLenstra.CubicPencilGeometry

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ

def hessian (f : Cubic) : ℤ × ℤ × ℤ :=
  (f.b^2 - f.a*f.c, f.b*f.c - f.a*f.e, f.c^2 - f.b*f.e)

def discriminant (f : Cubic) : ℤ :=
  (hessian f).2.1^2 - 4*(hessian f).1*(hessian f).2.2

def companion (f : Cubic) : Cubic :=
  ⟨2*f.b^3 - 3*f.a*f.b*f.c + f.a^2*f.e,
   f.b^2*f.c - 2*f.a*f.c^2 + f.a*f.b*f.e,
   2*f.b^2*f.e - f.a*f.c*f.e - f.b*f.c^2,
   3*f.b*f.c*f.e - f.a*f.e^2 - 2*f.c^3⟩

def pencil (f : Cubic) (s t : ℤ) : Cubic :=
  ⟨s*f.a + t*(companion f).a, s*f.b + t*(companion f).b,
   s*f.c + t*(companion f).c, s*f.e + t*(companion f).e⟩

def scaleHessian (m : ℤ) (h : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (m*h.1, m*h.2.1, m*h.2.2)

/-- A common zero of the leading coefficient and the trace lies over a branch value. -/
theorem hessian_common_zero {K : Type*} [Field K] [CharZero K]
    (a b c e : K) (ha : a = 0) (hj : 2*b^3 - 3*a*b*c + a^2*e = 0) :
    (b*c-a*e)^2 - 4*(b^2-a*c)*(c^2-b*e) = 0 := by
  subst a
  have hb : b = 0 := by simpa [mul_eq_zero, two_ne_zero] using hj
  simp [hb]

/-- Each Hessian coefficient has the same quadratic scale along this line. -/
theorem companion_pencil_hessian (f : Cubic) (s t : ℤ) :
    hessian (pencil f s t) = scaleHessian (s^2 - discriminant f*t^2) (hessian f) := by
  rcases f with ⟨a, b, c, e⟩
  dsimp [hessian, pencil, companion, discriminant, scaleHessian]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- The square class of the common discriminant stays fixed. -/
theorem companion_pencil_discriminant (f : Cubic) (s t : ℤ) :
    discriminant (pencil f s t) = discriminant f * (s^2 - discriminant f*t^2)^2 := by
  unfold discriminant at ⊢
  rw [companion_pencil_hessian]
  dsimp [scaleHessian, discriminant]
  ring

/-- The remaining two coefficients of a normalized quartic square. -/
theorem quadratic_square_expansion (l q t : ℚ) :
    (1 + l*t + q*t^2)^2 =
      1 + 2*l*t + (l^2 + 2*q)*t^2 + 2*l*q*t^3 + q^2*t^4 := by
  ring

end Syxtek.CohenLenstra.CubicPencilGeometry
