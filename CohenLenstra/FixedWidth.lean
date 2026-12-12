import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Local identities, the multiplicity estimate, and a two-parameter
limit criterion at the exact trivial 3-Sylow target. The uniform analytic
estimate is a hypothesis. -/
namespace Syxtek.FixedWidth

open Filter CohenLenstraHeuristics
open scoped Classical

theorem cubic_difference (v a b u x y z A B w t m : ℤ) (hv : v ≠ 0)
    (h₁ : a*z*x-v*y^2 = m*A) (h₂ : b*x*y-v*z^2 = m*B)
    (h₃ : v*w = 2*A*y+u*a) (h₄ : v*t = 2*B*z+u*b) :
    2*(a*z^3-b*y^3) = m*(b*w-a*t) := by
  apply mul_left_cancel₀ hv
  linear_combination 2*b*y*h₁ - 2*a*z*h₂ - m*b*h₃ + m*a*h₄

theorem full_modulus (E m r : ℤ) (h : 2*E = m*r) (h2 : IsCoprime m 2) :
    m ∣ E := by
  obtain ⟨s,t,k⟩ := h2
  refine ⟨s*E+t*r, ?_⟩
  linear_combination t*h - E*k

def determinant (v a b c : ℤ) := a*b*c-v^3

def sextic (v a b c x y z : ℤ) :=
  (b*c*x^3+a*c*y^3+a*b*z^3-3*v^2*x*y*z)^2 -
    4*determinant v a b c*(c*(x*y)^3+b*(x*z)^3+a*(y*z)^3-3*v*(x*y*z)^2)

theorem det_scale (t v a b c : ℤ) :
    determinant (t*v) (t*a) (t*b) (t*c) = t^3*determinant v a b c := by
  unfold determinant
  ring

theorem sextic_scale (t v a b c x y z : ℤ) :
    sextic (t*v) (t*a) (t*b) (t*c) (t*x) (t*y) (t*z) =
    t^10*sextic v a b c x y z := by
  unfold sextic
  rw [det_scale]
  ring

theorem scaled_discriminant (t v a b c x y z D : ℤ) (ht : t ≠ 0)
    (h : sextic (t*v) (t*a) (t*b) (t*c) (t*x) (t*y) (t*z) =
      (determinant (t*v) (t*a) (t*b) (t*c))^4*D) :
    sextic v a b c x y z = (determinant v a b c)^4*(t^2*D) := by
  rw [sextic_scale,det_scale] at h
  apply mul_left_cancel₀ (pow_ne_zero 10 ht)
  linear_combination h

theorem same_axis (p v a x y z m Y : ℤ) (hp : p ≠ 0)
    (h : a*(p^2*y)*(p^2*z)-v*(p^2*x)^2 = (p^3*m)*(p*Y)) :
    a*y*z-v*x^2 = m*Y := by
  apply mul_left_cancel₀ (pow_ne_zero 4 hp)
  linear_combination h

theorem index_shift (p M : ℤ) : (p^2)^3*M^2 = (p^3*M)^2 := by ring

theorem box_loss (x y z : ℝ) (hz : 0 ≤ z) (hzy : z ≤ y) :
    (x*z)^2 ≤ x*(x*y*z) := by
  nlinarith [mul_le_mul_of_nonneg_left hzy (show 0 ≤ x^2*z by positivity)]

theorem split_count (a b w q : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw : 1 ≤ w) (hq : 1 ≤ q) :
    (a/w+1)*(b/q+1) ≤ a*b/(w*q)+a+b+1 := by
  have x : a/w ≤ a := div_le_self (by linarith) hw
  have y : b/q ≤ b := div_le_self (by linarith) hq
  rw [show (a/w+1)*(b/q+1) = a*b/(w*q)+a/w+b/q+1 by ring]
  linarith

/-- Replacing a nonnegative count by its remainder can only change
a bounded score when at least one whole modulus has been used. -/
theorem residue_error (N L : ℕ) (W : ℕ → ℝ) (B : ℝ)
    (hb : 0 ≤ B) (hw : ∀ k, 0 ≤ W k ∧ W k ≤ B) :
    (L:ℝ) * |W N-W (N%L)| ≤ B*N := by
  by_cases h : N < L
  · rw [Nat.mod_eq_of_lt h,sub_self,abs_zero,mul_zero]
    positivity
  have a := hw N
  have b := hw (N%L)
  have d : |W N-W (N%L)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : (L:ℝ) ≤ N := by exact_mod_cast le_of_not_gt h
  calc
    _ ≤ L*B := mul_le_mul_of_nonneg_left d (by positivity)
    _ ≤ B*N := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left e hb

theorem residue_total {α : Type*} (s : Finset α) (N : α → ℕ) (L : ℕ)
    (W : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B) (hw : ∀ k, 0 ≤ W k ∧ W k ≤ B) :
    (L:ℝ) * ∑ i ∈ s, |W (N i)-W (N i%L)| ≤ B * ∑ i ∈ s, (N i:ℝ) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => residue_error (N i) L W B hb hw)

theorem residue_power (R S A X C : ℝ) (hr : 0 < R)
    (h : R^11*S ≤ 3*R^4*A) (ha : 24*A ≤ C*X*R^6) :
    8*R*S ≤ C*X := by
  apply le_of_mul_le_mul_left _ (show 0 < R^10 by positivity)
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ R^4 by positivity)]

noncomputable def frequency (X : ℕ) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 Unit)).card : ℝ) /
     (imagQuadRadicandsUpTo X).card

def fixedTest (f : ℕ → ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ X in atTop, |f R X-b| < ε

theorem uniform_approx (F : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (C : ℝ)
    (h : ∀ᶠ R : ℕ in atTop, ∀ᶠ X in atTop, |2*F X-1-A R X| ≤ C/R)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ X in atTop, |2*F X-1-A R X| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  filter_upwards [h,eventually_ge_atTop (n+1)] with R hR hr
  have e : (n:ℝ) < R := by exact_mod_cast (show n < R by omega)
  have hp : (0:ℝ) < R := lt_of_le_of_lt (by positivity) e
  have x := (div_lt_iff₀ he).mp (hn.trans e)
  filter_upwards [hR] with X hX
  exact hX.trans_lt ((div_lt_iff₀ hp).mpr (by linarith))

theorem fixed_iff (F : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (C c : ℝ)
    (h : ∀ᶠ R : ℕ in atTop, ∀ᶠ X in atTop, |2*F X-1-A R X| ≤ C/R) :
    Tendsto F atTop (nhds c) ↔ fixedTest A (2*c-1) := by
  constructor
  · intro hm ε he
    have p := Metric.tendsto_nhds.mp hm (ε/4) (by linarith)
    filter_upwards [uniform_approx F A C h (ε/2) (by linarith)] with R hR
    filter_upwards [p,hR] with X hX hA
    rw [Real.dist_eq] at hX
    obtain ⟨l,r⟩ := abs_lt.mp hX
    obtain ⟨u,v⟩ := abs_lt.mp hA
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro hm
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨R,hR,hA⟩ := ((uniform_approx F A C h ε he).and (hm ε he)).exists
    filter_upwards [hR,hA] with X hX hx
    rw [Real.dist_eq]
    obtain ⟨l,r⟩ := abs_lt.mp hX
    obtain ⟨u,v⟩ := abs_lt.mp hx
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem trivial_three_iff (A : ℕ → ℕ → ℝ) (C : ℝ)
    (h : ∀ᶠ R : ℕ in atTop, ∀ᶠ X in atTop, |2*frequency X-1-A R X| ≤ C/R) :
    Tendsto frequency atTop (nhds (cohenLenstraWeight 3 0 Unit)) ↔
      fixedTest A (2*cohenLenstraWeight 3 0 Unit-1) :=
  fixed_iff frequency A C _ h

end Syxtek.FixedWidth
