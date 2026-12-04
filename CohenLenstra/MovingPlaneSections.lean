module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.MovingPlaneSections

variable {R : Type*} [CommRing R]

def quartic (A k x y : R) := x^4 + A*x^2*y^2 + k^2*y^4
def middle₁ (k x y : R) := 64*x*y*(x^2+k*y^2)
def middle₂ (σ k x y : R) := -32*σ*x*y*(x^2-k*y^2)
def L (σ : R) := 64+32*σ
def M (σ : R) := 64-32*σ
def P (σ k x y : R) := L σ*x^2+M σ*k*y^2
def E (σ k x y : R) := M σ*x^2+L σ*k*y^2
def U (σ C k : R) := (L σ^2+M σ^2)*k-L σ*M σ*C

def K₀ (A C x y : R) := (A-C)*x*y
def R₀ (σ A C k x y : R) :=
  -64*(A-C)*x^2*y^2*(x^2+k*y^2)+P σ k x y*quartic A k x y
def K₁ (σ A C k x y : R) := (A-C)*E σ k x y
def R₁ (σ A C k x y : R) :=
  x*y*(-64*(A-C)*(x^2+k*y^2)*E σ k x y+U σ C k*quartic A k x y)

theorem norm_form_difference (A C k x y : R) :
    quartic A k x y-quartic C k x y=(A-C)*x^2*y^2 := by
  unfold quartic
  ring

theorem first_remainders (σ A C k x y : R) :
    R₀ σ A C k x y+K₀ A C x y*middle₁ k x y=P σ k x y*quartic A k x y ∧
    R₀ σ A C k x y+K₀ A C x y*middle₂ σ k x y=P σ k x y*quartic C k x y := by
  unfold R₀ K₀ middle₁ middle₂ P L M quartic
  constructor <;> ring

theorem second_remainders (σ A C k x y : R) :
    R₁ σ A C k x y+K₁ σ A C k x y*middle₁ k x y=x*y*U σ C k*quartic A k x y ∧
    R₁ σ A C k x y+K₁ σ A C k x y*middle₂ σ k x y=
      x*y*(U σ C k-(A-C)*L σ*M σ)*quartic C k x y := by
  unfold R₁ K₁ middle₁ middle₂ E U L M quartic
  constructor <;> ring

theorem section_determinant (σ A C k x y : R) :
    R₀ σ A C k x y*K₁ σ A C k x y-R₁ σ A C k x y*K₀ A C x y=
      (A-C)*L σ*M σ*quartic A k x y*quartic C k x y := by
  unfold R₀ K₁ R₁ K₀ P E U L M quartic
  ring

/-- In lattice coordinates, some parallelogram with the given vector has area at least one. -/
theorem nonzero_lattice_area (x y a b c d : ℤ) (vector : x≠0 ∨ y≠0) (frame : a*d-b*c≠0) :
    1≤|x*b-y*a| ∨ 1≤|x*d-y*c| := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have s : x*b-y*a=0 := by
    apply abs_eq_zero.mp
    have := abs_nonneg (x*b-y*a)
    omega
  have t : x*d-y*c=0 := by
    apply abs_eq_zero.mp
    have := abs_nonneg (x*d-y*c)
    omega
  have sx : x*(a*d-b*c)=0 := by
    calc
      x*(a*d-b*c) = a*(x*d-y*c)-c*(x*b-y*a) := by ring
      _ = 0 := by rw [s,t]; ring
  have sy : y*(a*d-b*c)=0 := by
    calc
      y*(a*d-b*c) = b*(x*d-y*c)-d*(x*b-y*a) := by ring
      _ = 0 := by rw [s,t]; ring
  exact vector.elim (fun h => h ((mul_eq_zero.mp sx).resolve_right frame))
    (fun h => h ((mul_eq_zero.mp sy).resolve_right frame))

theorem euclidean_area_bound (x y u v : ℝ) :
    (x*v-y*u)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  have h : (x^2+y^2)*(u^2+v^2)-(x*v-y*u)^2=(x*u+y*v)^2 := by ring
  linarith [sq_nonneg (x*u+y*v)]

end Syxtek.CohenLenstra.MovingPlaneSections

#print axioms Syxtek.CohenLenstra.MovingPlaneSections.norm_form_difference
#print axioms Syxtek.CohenLenstra.MovingPlaneSections.first_remainders
#print axioms Syxtek.CohenLenstra.MovingPlaneSections.second_remainders
#print axioms Syxtek.CohenLenstra.MovingPlaneSections.section_determinant
#print axioms Syxtek.CohenLenstra.MovingPlaneSections.nonzero_lattice_area
#print axioms Syxtek.CohenLenstra.MovingPlaneSections.euclidean_area_bound
