import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Identities for a last-digit projection of the local indicator. -/

namespace Syxtek.PrimeProjections

variable {R : Type*} [CommRing R]

def m (a b c v : R) := a*b*c-v^3
def A (a v x y z : R) := a*y*z-v*x^2
def g (a b c v x y z : R) := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z
def F (a b c v x y z : R) := (g a b c v x y z)^2 -
  4*m a b c v*(c*x^3*y^3+b*x^3*z^3+a*y^3*z^3-3*v*(x*y*z)^2)
def H (a b c v x y z : R) := g a b c v x y z*(b*c*x^2-v^2*y*z) -
  2*m a b c v*(x^2*(c*y^3+b*z^3)-2*v*x*y^2*z^2)
def T (a b c v x y z : R) := a*g a b c v x y z-2*m a b c v*x^3
def U (a b c v x y z : R) := v*g a b c v x y z-2*m a b c v*x*y*z

theorem row (a b c v x y z : R) :
    A a v x y z*H a b c v x y z + T a b c v x y z*A b v y z x*A c v z x y =
    -(v*x)*F a b c v x y z := by
  unfold H F T g m A
  ring

theorem product (a b c v x y z : R) :
    U a b c v x y z*H a b c v x y z +
    A a v x y z*T b c a v y z x*T c a b v z x y =
    -(m a b c v*y*z)*F a b c v x y z := by
  unfold H F T U g m A
  ring

theorem nonzero [IsDomain R] {y w j k n : R}
    (hs : y*n+w*j*k = 0) (hw : w ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) :
    n ≠ 0 := by
  intro hn
  rw [hn, mul_zero, zero_add] at hs
  exact mul_ne_zero (mul_ne_zero hw hj) hk hs

theorem difference (p : ℕ) (h : 0 < p) (a : ℚ) :
    a - ((p:ℚ)-1)/p = 1/p - (1-a) := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp
  ring

variable {ι : Type*} [DecidableEq ι]

def block (s t : Finset ι) (f g : ι → ℝ) :=
  (∏ i ∈ t, f i) * ∏ i ∈ s \ t, g i

theorem absolute (s : Finset ι) (f g : ι → ℝ) :
    ∑ t ∈ s.powerset, |block s t f g| = ∏ i ∈ s, (|f i|+|g i|) := by
  simp only [block, abs_mul, Finset.abs_prod]
  exact (Finset.prod_add (fun i => |f i|) (fun i => |g i|) s).symm

theorem mass (s : Finset ι) (f : ι → ℝ) :
    ∑ t ∈ s.powerset, block s t f (fun i => 1-f i) = 1 := by
  unfold block
  rw [← Finset.prod_add]
  simp

theorem cap (s : Finset ι) (f g b : ι → ℝ)
    (h : ∀ i ∈ s, |f i|+|g i| ≤ b i) :
    ∑ t ∈ s.powerset, |block s t f g| ≤ ∏ i ∈ s, b i := by
  rw [absolute]
  exact Finset.prod_le_prod (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) h

end Syxtek.PrimeProjections

#print axioms Syxtek.PrimeProjections.row
#print axioms Syxtek.PrimeProjections.product
#print axioms Syxtek.PrimeProjections.nonzero
#print axioms Syxtek.PrimeProjections.difference
#print axioms Syxtek.PrimeProjections.absolute
#print axioms Syxtek.PrimeProjections.mass
#print axioms Syxtek.PrimeProjections.cap
