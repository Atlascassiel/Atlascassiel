import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Partial Cohen-Lenstra lemmas by Syxtek (Atlascassiel) with Codex, from Left to Solve Activity. -/

-- uses note #2454335 (CubicSupport)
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

-- uses note #2456755 (NormSupport)
namespace Syxtek.CubicNorm

variable {R : Type*} [CommRing R]

abbrev V (K : Type*) := K × K × K

def scale (d : R) (x : V R) : V R := (d*x.1,d*x.2.1,d*x.2.2)

def mul (b : R) (x y : V R) : V R :=
  (x.1*y.1+b*(x.2.1*y.2.2+x.2.2*y.2.1),
   x.1*y.2.1+x.2.1*y.1+b*x.2.2*y.2.2,
   x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)

def adj (b : R) (x : V R) : V R :=
  (x.1^2-b*x.2.1*x.2.2, b*x.2.2^2-x.1*x.2.1, x.2.1^2-x.1*x.2.2)

def norm (b : R) (x : V R) : R :=
  x.1^3+b*x.2.1^3+b^2*x.2.2^3-3*b*x.1*x.2.1*x.2.2

theorem transport (b : R) (x w : V R) :
    mul b w (adj b (mul b x w)) = scale (norm b w) (adj b x) := by
  simp only [mul, adj, scale, norm, Prod.mk.injEq]
  repeat' constructor
  all_goals ring

theorem carry (b m : R) (w z j : V R) :
    mul b w (adj b (scale m z)) = scale m (scale m (mul b w (adj b z))) ∧
    scale (norm b w) (scale m j) = scale m (scale (norm b w) j) := by
  simp only [scale, mul, adj, Prod.mk.injEq]
  repeat' constructor
  all_goals ring

theorem transfer [IsDomain R] (b m : R) (x w z j : V R) (hm : m ≠ 0)
    (hx : adj b x = scale m j) (hw : mul b x w = scale m z) :
    scale (norm b w) j = scale m (mul b w (adj b z)) := by
  have h := (transport b x w).symm
  rw [hx, hw, (carry b m w z j).1, (carry b m w z j).2] at h
  simpa only [scale, Prod.mk.injEq, mul_right_inj' hm] using h

theorem support [IsDomain R] (b m : R) (x w z j : V R) (hm : m ≠ 0)
    (hx : adj b x = scale m j) (hw : mul b x w = scale m z)
    (f : V R → R) (hf : ∀ a y, f (scale a y) = a * f y)
    (hj : IsCoprime m (f j)) : m ∣ norm b w := by
  have h := congrArg f (transfer b m x w z j hm hx hw)
  rw [hf, hf] at h
  exact hj.dvd_of_dvd_mul_right ⟨_, h⟩

theorem norm_prod (b : R) (x w : V R) :
    norm b (mul b x w) = norm b x * norm b w := by
  unfold mul norm
  ring

theorem norm_scale (b m : R) (z : V R) :
    norm b (scale m z) = m^2 * (m * norm b z) := by
  unfold scale norm
  ring

theorem support_norm [IsDomain R] (b m l : R) (x w z : V R) (hm : m ≠ 0)
    (hx : norm b x = m^2*l) (hw : mul b x w = scale m z)
    (hl : IsCoprime m l) : m ∣ norm b w := by
  have h := norm_prod b x w
  rw [hw, hx, norm_scale, mul_assoc (m^2) l] at h
  exact hl.dvd_of_dvd_mul_left ⟨norm b z, mul_left_cancel₀ (pow_ne_zero 2 hm) h.symm⟩

end Syxtek.CubicNorm

-- uses note #2458704 (ExtraDigit)
namespace Syxtek.ExtraDigit

variable {R : Type*} [CommRing R]

def u (a v x y z : R) := a*x^2-v*y*z

def C (a b c v x y z : R) := a*x^3+b*y^3+c*z^3-3*v*x*y*z

def K (a b c v x y z : R) :=
  (a*x^3)^2+(b*y^3)^2+(c*z^3)^2-
  3*v*x*y*z*(a*x^3+b*y^3+c*z^3)+6*(v*x*y*z)^2

theorem row (a b c v x y z : R) :
    a*u b v y z x*u c v z x y-v*(u a v x y z)^2 =
    (a*b*c-v^3)*(y*z)^2-a*v*x*C a b c v x y z := by
  unfold u C
  ring

theorem slope (a b c v x y z : R) :
    b*c*(u a v x y z)^2-v^2*u b v y z x*u c v z x y =
    (a*b*c-v^3)*(a*x^4-2*v*x^2*y*z)+v^3*x*C a b c v x y z := by
  unfold u C
  ring

theorem recover (a b c v x y z : R) :
    let i := u a v x y z
    let j := u b v y z x
    let k := u c v z x y
    b*c*i^3+a*c*j^3+a*b*k^3-3*v^2*i*j*k =
    (a*b*c-v^3)*K a b c v x y z+v^3*(C a b c v x y z)^2 := by
  unfold u K C
  ring

theorem trace_row (a b c v x y z : R) :
    a*K a b c v x y z-2*(u a v x y z)^3 =
    -2*(a*b*c-v^3)*(y*z)^3+a*(b*y^3+c*z^3-a*x^3)*C a b c v x y z := by
  unfold u K C
  ring

theorem normal (a v x y z : R) :
    -2*(y*z)^3*(a*(a*x^4-2*v*x^2*y*z)-2*(u a v x y z)^2)+
    4*v*u a v x y z*(y*z)^4 = a^2*(2*(x*y*z)^3*x) := by
  unfold u
  ring

theorem other (a b c v x y z : R) :
    -2*(x*z)^3*(a*x^4-2*v*x^2*y*z)-2*(x*z)^4*u c v z x y =
    b*(2*(x*y*z)^3*x)-2*x*(x*z)^3*C a b c v x y z := by
  unfold u C
  ring

theorem phase (a b c v x y z h i j k : R) (zero : C a b c v x y z = 0) :
    C a b c v (x+h*i) (y+h*j) (z+h*k) =
    3*h*(u a v x y z*i+u b v y z x*j+u c v z x y*k)+
    3*h^2*(x*u a v i j k+y*u b v j k i+z*u c v k i j)+h^3*C a b c v i j k := by
  unfold u C at *
  linear_combination zero

end Syxtek.ExtraDigit

-- uses note #2459670 (SlopeChart)
namespace Syxtek.SlopeChart

variable {R : Type*} [CommRing R]

def m (a b c v : R) := a*b*c-v^3

def g (a b c v x y z : R) := b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z

def F (a b c v x y z : R) :=
  g a b c v x y z ^ 2 - 4*m a b c v*(c*x^3*y^3+b*x^3*z^3+a*y^3*z^3-3*v*(x*y*z)^2)

def t (a b c v x y z : R) := a*g a b c v x y z-2*m a b c v*x^3

def u (a b c v x y z : R) := v*g a b c v x y z-2*m a b c v*x*y*z

theorem constant (a b c v x y z : R) :
    let i := t a b c v x y z
    let j := t b c a v y z x
    let k := t c a b v z x y
    let l := u a b c v x y z
    i*j*k-l^3=(3*v^2*l-a*b*k-b*c*i-a*c*j)*F a b c v x y z := by
  unfold t u F g m
  ring

theorem linear (a b c v x y z : R) :
    let i := t a b c v x y z
    let j := t b c a v y z x
    let k := t c a b v z x y
    let l := u a b c v x y z
    a*j*k+b*i*k+c*i*j-3*v*l^2= -(m a b c v)*F a b c v x y z := by
  unfold t u F g m
  ring

theorem curvature (a b c v x y : R) :
    let A := a*x^2-v*y
    let B := b*y^2-v*x
    a*x*B^2+b*y*A^2+v*A*B =
    x*y*(a*b*(a*x^3+b*y^3+c-3*v*x*y)-m a b c v) := by
  unfold m
  ring

theorem ratio [IsDomain R] (x y : R) (hy : y ≠ 0)
    (h2 : x^2 = y^2) (h3 : x^3 = y^3) : x = y := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hy)
  rw [← h2, ← pow_succ', h3, h2, pow_succ']

end Syxtek.SlopeChart

-- uses note #2462582 (PrimeProjections)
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

-- uses note #2463393 (ShortPeriods)
namespace Syxtek.ShortPeriods

variable {ι : Type*} [DecidableEq ι]

def term (s a : Finset ι) (c u : ι → ℝ) :=
  (∏ p ∈ a, c p) * ∏ p ∈ s \ a, u p

theorem expand (s : Finset ι) (P U : ι → ℝ) :
    (∏ p ∈ s, P p) = ∑ a ∈ s.powerset, term s a (fun p => -(U p - P p)) U := by
  unfold term
  rw [← Finset.prod_add]
  simp

theorem weight (s a : Finset ι) (c u w : ι → ℝ) :
    (∏ p ∈ a, w p) * term s a c u = term s a (fun p => w p * c p) u := by
  simp only [term, Finset.prod_mul_distrib, mul_assoc]

theorem tail (s : Finset ι) (c u w : ι → ℝ) (T : ℝ)
    (hc : ∀ p, 0 ≤ c p) (hu : ∀ p, 0 ≤ u p) (hw : ∀ p, 0 ≤ w p) :
    T * (∑ a ∈ s.powerset, if T < ∏ p ∈ a, w p then term s a c u else 0) ≤
       ∏ p ∈ s, (w p * c p + u p) := by
  rw [Finset.mul_sum, Finset.prod_add]
  apply Finset.sum_le_sum
  intro a _
  change _ ≤ term s a (fun p => w p * c p) u
  rw [← weight]
  have hn : 0 ≤ term s a c u := mul_nonneg (Finset.prod_nonneg fun i _ => hc i)
    (Finset.prod_nonneg fun i _ => hu i)
  split
  · exact mul_le_mul_of_nonneg_right (le_of_lt ‹_›) hn
  · rw [mul_zero]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hw i) hn

theorem period (b d g a r h : ℕ) (ha : a ≤ b) (hb : b ≤ h) (hd : d ≤ h) :
    12 * (a*d)^2 * (b*g) * r ≤ 12 * h^4 * (b*g*r) := by
  rw [mul_assoc (12 * (a*d)^2)]
  apply Nat.mul_le_mul_right
  rw [show h^4 = (h*h)^2 by ring]
  exact Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (Nat.mul_le_mul (ha.trans hb) hd) 2)

end Syxtek.ShortPeriods

-- uses note #2464886 (QuotientBias)
namespace Syxtek.QuotientBias

abbrev F := ZMod 3

def char3 (x : F) : ℤ := if x = 0 then 2 else -1

theorem scalar (a t : F) :
    (∑ x : F, char3 (a*x+t)) = if a = 0 then 3*char3 t else 0 := by
  revert a t
  decide

theorem gate (x y : F) :
    3 * (if x = 0 then char3 y else 0) =
    char3 y + char3 (x+y) + char3 (x-y) := by
  revert x y
  decide

def lin (a b c t x y z : F) := c*z+(b*y+(a*x+t))

theorem total (a b c t : F) :
    (∑ x : F, ∑ y : F, ∑ z : F, char3 (lin a b c t x y z)) =
    if a = 0 ∧ b = 0 ∧ c = 0 then 27 * char3 t else 0 := by
  unfold lin
  simp_rw [scalar]
  by_cases hc : c = 0
  · simp only [hc, if_true, ← Finset.mul_sum, scalar]
    by_cases hb : b = 0
    · simp only [hb, if_true, ← Finset.mul_sum, scalar]
      by_cases ha : a = 0 <;> simp [ha]
      ring
    · simp [hb]
  · simp [hc]

theorem slice (a b c u v w t : F) (hn : ¬(u = 0 ∧ v = 0 ∧ w = 0)) :
    (∑ x : F, ∑ y : F, ∑ z : F,
      if lin a b c t x y z = 0 then char3 (lin u v w 0 x y z) else 0) =
      9 * ((if a = -u ∧ b = -v ∧ c = -w then char3 t else 0) +
           (if a = u ∧ b = v ∧ c = w then char3 t else 0)) := by
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  have add (x y z : F) : lin a b c t x y z + lin u v w 0 x y z =
      lin (a+u) (b+v) (c+w) t x y z := by unfold lin; ring
  have sub (x y z : F) : lin a b c t x y z - lin u v w 0 x y z =
      lin (a-u) (b-v) (c-w) t x y z := by unfold lin; ring
  simp_rw [Finset.mul_sum, gate, add, sub, Finset.sum_add_distrib]
  rw [total, total, total]
  simp only [hn, if_false, zero_add, add_eq_zero_iff_eq_neg, sub_eq_zero]
  split_ifs <;> ring

abbrev V := F × F × F

def cut (a b c t : F) (n : V) :=
  ∑ x : F, ∑ y : F, ∑ z : F,
    if lin a b c t x y z = 0 then char3 (lin n.1 n.2.1 n.2.2 0 x y z) else 0

theorem project (a b c t : F) (P : V → ℤ) (h : P (0,0,0) = 0)
    (he : P (-a,-b,-c) = P (a,b,c)) :
    (∑ n : V, P n * cut a b c t n) = 18 * char3 t * P (a,b,c) := by
  have aux (n : V) : P n * cut a b c t n =
      (if n = (-a,-b,-c) then 9*char3 t*P n else 0) +
      (if n = (a,b,c) then 9*char3 t*P n else 0) := by
    rcases n with ⟨u,v,w⟩
    by_cases hz : u = 0 ∧ v = 0 ∧ w = 0
    · rcases hz with ⟨rfl,rfl,rfl⟩
      simp [h]
    · unfold cut
      rw [slice a b c u v w t hz]
      simp only [Prod.mk.injEq, neg_eq_iff_eq_neg, eq_comm (a := a), eq_comm (a := b), eq_comm (a := c)]
      split_ifs <;> ring
  simp_rw [aux, Finset.sum_add_distrib]
  simp [he]
  ring

end Syxtek.QuotientBias
