module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

public section

namespace Syxtek.CohenLenstra.CubicDescent

/-- After cancellation of the three shrinking factors, only the per-round
    loss remains. The final box is empty. -/
theorem telescope (f : ℕ → ℝ) (K D : ℝ) (hD : 1 ≤ D) (hK : 0 ≤ K)
    (n : ℕ) (h : ∀ i < n, f i ≤ K + D*f (i+1)) (hn : f n = 0) :
    f 0 ≤ n*K*D^n := by
  induction n generalizing f with
  | zero => simp [hn]
  | succ n ih =>
    have step := ih (fun i => f (i+1)) (fun i hi => h (i+1) (Nat.succ_lt_succ hi)) hn
    calc
      f 0 ≤ K + D*f (0+1) := h 0 (Nat.succ_pos _)
      _ ≤ K*D^(n+1) + D*(n*K*D^n) :=
        add_le_add (le_mul_of_one_le_right hK (one_le_pow₀ hD))
          (mul_le_mul_of_nonneg_left step (zero_le_one.trans hD))
      _ = _ := by rw [Nat.cast_succ]; ring

variable {R : Type*} [CommRing R]

def form (j t a b c v X Y z : R) :=
  j*(a*b*c-v^3)-t*(a*X^3+b*Y^3+c*z^3-3*v*X*Y*z)

/-- Fix a,b,j,t,z. After projecting away c, integrality is a cubic congruence. -/
theorem project (j t a b c v X Y z : R) :
    form j t a b c v X Y z =
    (j*a*b-t*z^3)*c - (j*v^3+t*a*X^3+t*b*Y^3-3*t*v*X*Y*z) := by
  unfold form
  ring

/-- Independent weights for all three coefficient choices. -/
theorem weights (j t a b c v X Y z u w s : R) :
    form j t (a*u^3) (b*w^3) (c*s^3) (v*u*w*s) (X*w*s) (Y*u*s) (z*u*w) =
      (u*w*s)^3 * form j t a b c v X Y z := by
  unfold form
  ring

/-- A coefficientwise projective ball works even for nonunit y. -/
theorem projective_ball (a b c d r m x y n h₀ h₁ h₂ h₃ : R)
    (e₀ : a*r^3 + b*r^2 + c*r + d = n*h₀)
    (e₁ : m*(3*a*r^2+2*b*r+c) = n*h₁)
    (e₂ : m^2*(3*a*r+b) = n*h₂)
    (e₃ : m^3*a = n*h₃) :
    n ∣ a*(r*y+m*x)^3 + b*(r*y+m*x)^2*y + c*(r*y+m*x)*y^2 + d*y^3 := by
  refine ⟨h₀*y^3+h₁*x*y^2+h₂*x^2*y+h₃*x^3, ?_⟩
  linear_combination y^3*e₀ + x*y^2*e₁ + x^2*y*e₂ + x^3*e₃

/-- Three projections cost the sixth inverse power of the shrinking ratio.
    L is the inverse ratio and D includes all cover and packing factors. -/
theorem one_round (n₀ n₁ n₂ n₃ C D L : ℝ) (hD : 0 ≤ D)
    (h₀ : n₀ ≤ C + D*L^2*n₁) (h₁ : n₁ ≤ C + D*L^2*n₂)
    (h₂ : n₂ ≤ C + D*L^2*n₃) :
    n₀ ≤ (1 + D*L^2 + D^2*L^4)*C + D^3*L^6*n₃ := by
  linear_combination h₀ + D*L^2*h₁ + (D*L^2)^2*h₂
end Syxtek.CohenLenstra.CubicDescent

#print axioms Syxtek.CohenLenstra.CubicDescent.telescope
#print axioms Syxtek.CohenLenstra.CubicDescent.project
#print axioms Syxtek.CohenLenstra.CubicDescent.weights
#print axioms Syxtek.CohenLenstra.CubicDescent.projective_ball
#print axioms Syxtek.CohenLenstra.CubicDescent.one_round
