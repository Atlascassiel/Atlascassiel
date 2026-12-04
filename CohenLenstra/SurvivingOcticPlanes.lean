module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Syxtek.CohenLenstra.SurvivingOcticPlanes

structure Cubic where
  A : ℤ
  B : ℤ
  C : ℤ
  E : ℤ

def norm (f : Cubic) := f.B^2-f.A*f.C
def mid (f : Cubic) := f.B*f.C-f.A*f.E
def last (f : Cubic) := f.C^2-f.B*f.E
def disc (f : Cubic) := (mid f)^2-4*norm f*last f
def trace (f : Cubic) := 2*norm f*f.B-f.A*mid f

/-- Use the two column vectors (-k,1) and (-1,0), with determinant one. -/
def rotated (f : Cubic) (k : ℤ) : Cubic :=
  ⟨-f.A*k^3+3*f.B*k^2-3*f.C*k+f.E, -f.A*k^2+2*f.B*k-f.C,
    -f.A*k+f.B, -f.A⟩

theorem cubic_norm_certificate (f : Cubic) : (trace f)^2-disc f*f.A^2=4*(norm f)^3 := by
  unfold trace disc norm mid last
  ring

theorem rotated_invariants (f : Cubic) (k : ℤ) :
    norm (rotated f k)=norm f*k^2-mid f*k+last f ∧ disc (rotated f k)=disc f := by
  unfold disc norm mid last rotated
  constructor <;> ring

def G (s t : ℤ) := 5*(25*s^4+130*s^2*t^2+729*t^4)*(25*s^4-2430*s^2*t^2+729*t^4)
def first (s t : ℤ) : Cubic :=
  ⟨-70*s*t, -5*s^2-27*t^2, 30*s*t, 25*s^2+135*t^2⟩
def second (s t : ℤ) : Cubic :=
  ⟨20*s*t, -5*s^2+27*t^2, 60*s*t, 25*s^2-135*t^2⟩
def plus (s t : ℤ) : Cubic :=
  ⟨2*s*t, -5*s^2+9*t^2, -90*s*t, 25*s^2-3645*t^2⟩
def minus (s t : ℤ) : Cubic :=
  ⟨5*t^2-25*s^2, 30*s*t, 5*s^2-81*t^2, -54*s*t⟩

theorem four_discriminants (s t : ℤ) :
    disc (first s t)= -4*G s t ∧ disc (second s t)= -4*G s t ∧
    disc (plus s t)= -4*G s t ∧ disc (minus s t)= -4*G s t := by
  unfold disc norm mid last first second plus minus G
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- These are the two previously implicit product directions in integral cubic coordinates. -/
theorem product_traces (s t : ℤ) :
    trace (plus s t)= -250*s^6-1250*s^4*t^2-12150*s^2*t^4+1458*t^6 ∧
    trace (minus s t)= -22500*s^5*t-117000*s^3*t^3+35100*s*t^5 := by
  unfold trace norm mid plus minus
  constructor <;> ring

theorem least_norm_polynomials (s t : ℤ) :
    norm (rotated (first s t) 2)=225*s^4-3200*s^3*t+11730*s^2*t^2-17280*s*t^3+6561*t^4 ∧
    norm (rotated (second s t) 4)=525*s^4+3200*s^3*t-21270*s^2*t^2-17280*s*t^3+15309*t^4 ∧
    norm (plus s t)=(5*s^2+9*t^2)^2 ∧
    norm (minus s t)=125*s^4-1150*s^2*t^2+405*t^4 := by
  unfold norm rotated first second plus minus
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem coordinate_polynomials (s t : ℤ) :
    (rotated (first s t) 2).A= -35*s^2+380*s*t-189*t^2 ∧
    (rotated (second s t) 4).A= -215*s^2-2000*s*t+1161*t^2 ∧
    (plus s t).A=2*s*t ∧ (minus s t).A=5*t^2-25*s^2 := by
  unfold rotated first second plus minus
  exact ⟨by ring, by ring, rfl, rfl⟩

/-- Every vector off the first axis is longer under this discriminant inequality. -/
theorem off_axis_norm {a b c : ℤ} (ha : 0<a) (gap : 4*a^2<4*a*c-b^2)
    (x y : ℤ) (hy : y≠0) : a<a*x^2+b*x*y+c*y^2 := by
  have hy1 : 1≤y^2 := by have := sq_pos_of_ne_zero hy; omega
  have dd : 0≤4*a*c-b^2 := by nlinarith [sq_nonneg a]
  have bound : 4*a*c-b^2 ≤ (4*a*c-b^2)*y^2 := by
    simpa using mul_le_mul_of_nonneg_left hy1 dd
  have gap' : 4*a*a < 4*a*(a*x^2+b*x*y+c*y^2) := by
    nlinarith [sq_nonneg (2*a*x+b*y)]
  by_contra! h
  have := mul_le_mul_of_nonneg_left h (show (0:ℤ)≤4*a by positivity)
  omega

/-- Two homogeneous Bezout identities exclude common prime divisors outside the resultant. -/
theorem common_prime_in_resultant {p R s t a b u v w z : ℤ} {n : ℕ}
    (hp : Prime p) (prim : ¬(p ∣ s ∧ p ∣ t)) (ha : p ∣ a) (hb : p ∣ b)
    (atS : R*s^n=a*u+b*v) (atT : R*t^n=a*w+b*z) : p ∣ R := by
  by_contra h
  have hs : p ∣ R*s^n := atS ▸ dvd_add (dvd_mul_of_dvd_left ha u) (dvd_mul_of_dvd_left hb v)
  have ht : p ∣ R*t^n := atT ▸ dvd_add (dvd_mul_of_dvd_left ha w) (dvd_mul_of_dvd_left hb z)
  exact prim ⟨hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hs).resolve_left h),
    hp.dvd_of_dvd_pow ((hp.dvd_or_dvd ht).resolve_left h)⟩

/-- On a primitive parameter vector, every common divisor divides the fixed resultant. -/
theorem common_divisor_in_resultant {d R s t a b u v w z : ℤ} {n : ℕ}
    (prim : IsCoprime s t) (ha : d ∣ a) (hb : d ∣ b)
    (atS : R*s^n=a*u+b*v) (atT : R*t^n=a*w+b*z) : d ∣ R := by
  have hs : d ∣ R*s^n := atS ▸ dvd_add (dvd_mul_of_dvd_left ha u) (dvd_mul_of_dvd_left hb v)
  have ht : d ∣ R*t^n := atT ▸ dvd_add (dvd_mul_of_dvd_left ha w) (dvd_mul_of_dvd_left hb z)
  obtain ⟨i,j,h⟩ := (prim.pow : IsCoprime (s^n) (t^n))
  have e : i*(R*s^n)+j*(R*t^n)=R := by
    calc
      i*(R*s^n)+j*(R*t^n) = R*(i*s^n+j*t^n) := by ring
      _ = R := by rw [h, mul_one]
  exact e ▸ dvd_add (dvd_mul_of_dvd_right hs i) (dvd_mul_of_dvd_right ht j)

def central (s t h : ℤ) : Prop := 0<h ∧ h^2<G s t

theorem central_scale (k s t h : ℤ) (hk : 0<k) :
    central (k*s) (k*t) (k^4*h) ↔ central s t h := by
  have g : G (k*s) (k*t)=k^8*G s t := by unfold G; ring
  have e : (k^4*h)^2=k^8*h^2 := by ring
  have h4 : 0<k^4 := by positivity
  have h8 : 0<k^8 := by positivity
  unfold central
  rw [g,e]
  constructor
  · rintro ⟨hpos,hsmall⟩
    constructor
    · by_contra! bad
      have := mul_nonpos_of_nonneg_of_nonpos h4.le bad
      omega
    · by_contra! bad
      have := mul_le_mul_of_nonneg_left bad h8.le
      omega
  · rintro ⟨hpos,hsmall⟩
    exact ⟨mul_pos h4 hpos, mul_lt_mul_of_pos_left hsmall h8⟩

def allCentral (s t : ℤ) : Prop :=
  central s t (norm (rotated (first s t) 2)) ∧ central s t (norm (rotated (second s t) 4)) ∧
  central s t (norm (plus s t)) ∧ central s t (norm (minus s t))

set_option maxHeartbeats 1200000 in
/-- The Bernstein coefficients of the four norms and the four discriminant gaps are positive. -/
theorem positive_sector (u v : ℤ) (hu : 0<u) (hv : 0<v) :
    allCentral (543*u+545*v) (1000*(u+v)) := by
  unfold allCentral central norm rotated first second plus minus G
  repeat' constructor
  all_goals apply sub_pos.mp
  all_goals ring_nf
  all_goals positivity

theorem sector_least_norm_bounds (s t : ℤ) (lo : 543*t<1000*s) (hi : 1000*s<545*t) :
    allCentral s t := by
  have base := positive_sector (545*t-1000*s) (1000*s-543*t) (by omega) (by omega)
  have eqs : 543*(545*t-1000*s)+545*(1000*s-543*t)=2000*s := by ring
  have eqt : 1000*((545*t-1000*s)+(1000*s-543*t))=2000*t := by ring
  rw [eqs,eqt] at base
  unfold allCentral at base ⊢
  have h₁ : norm (rotated (first (2000*s) (2000*t)) 2)=2000^4*norm (rotated (first s t) 2) := by
    unfold norm rotated first; ring
  have h₂ : norm (rotated (second (2000*s) (2000*t)) 4)=2000^4*norm (rotated (second s t) 4) := by
    unfold norm rotated second; ring
  have h₃ : norm (plus (2000*s) (2000*t))=2000^4*norm (plus s t) := by unfold norm plus; ring
  have h₄ : norm (minus (2000*s) (2000*t))=2000^4*norm (minus s t) := by unfold norm minus; ring
  simpa only [h₁,h₂,h₃,h₄,central_scale 2000 s t _ (by decide)] using base

def numerator (z : ℝ) := -35*z^2+380*z-189
def denominator (z : ℝ) := -215*z^2-2000*z+1161

theorem ratio_cross_difference (u v : ℝ) :
    numerator v*denominator u-numerator u*denominator v =
      (v-u)*(151700*u*v-81270*(u+v)+63180) := by
  unfold numerator denominator
  ring

theorem ratio_increasing {u v : ℝ} (lo : 543/1000≤u) (increasing : u<v) (hi : v≤545/1000) :
    numerator u/denominator u < numerator v/denominator v := by
  have posDen (z : ℝ) (hlo : 543/1000≤z) (hhi : z≤545/1000) : 0<denominator z := by
    have hz : z^2≤(545/1000 : ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show (0:ℝ)≤545/1000+z by linarith)]
    unfold denominator
    linarith
  have p : (543/1000 : ℝ)*(543/1000)≤u*v :=
    mul_le_mul lo (le_trans lo increasing.le) (by norm_num) (by linarith)
  have q : 0 < 151700*u*v-81270*(u+v)+63180 := by linarith
  have result := mul_pos (sub_pos.mpr increasing) q
  apply (div_lt_div_iff₀ (posDen u lo (increasing.le.trans hi)) (posDen v (lo.trans increasing.le) hi)).2
  linarith only [ratio_cross_difference u v, result]

end Syxtek.CohenLenstra.SurvivingOcticPlanes

#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.cubic_norm_certificate
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.rotated_invariants
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.four_discriminants
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.product_traces
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.least_norm_polynomials
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.coordinate_polynomials
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.off_axis_norm
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.common_prime_in_resultant
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.common_divisor_in_resultant
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.ratio_cross_difference
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.central_scale
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.positive_sector
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.sector_least_norm_bounds
#print axioms Syxtek.CohenLenstra.SurvivingOcticPlanes.ratio_increasing
