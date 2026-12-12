import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! The discriminant forces a generating residue on a full unit line. -/
namespace Syxtek.UnitLines

def traceN (v a b c x y z : ℤ) :=
  v*(b*c*x^3+a*c*y^3+a*b*z^3) - (2*a*b*c+v^3)*x*y*z

theorem base_identity (a b c v l k : ℤ) :
    let m := a*b*c-v^3
    a * traceN v a b c 1 l k =
      v^2*(a*l*k-v)^2 - (a*l*k-v)*m - a^2*(b*k-v*l^2)*(c*l-v*k^2) := by
  unfold traceN
  ring

theorem base_integral (a b c v l k m A B C : ℤ)
    (hm : m = a*b*c-v^3) (ha : IsCoprime m a)
    (h₁ : a*l*k-v = m*A) (h₂ : b*k-v*l^2 = m*B) (h₃ : c*l-v*k^2 = m*C) :
    m^2 ∣ traceN v a b c 1 l k := by
  apply (ha.pow_left (m := 2)).dvd_of_dvd_mul_left
  refine ⟨v^2*A^2 - A - a^2*B*C, ?_⟩
  have e := base_identity a b c v l k
  dsimp only at e
  rw [e, ← hm, h₁, h₂, h₃]
  ring

theorem norm_lifts (a b c v l k m x s t A B C : ℤ)
    (h₁ : a*l*k-v = m*A) (h₂ : b*k-v*l^2 = m*B) (h₃ : c*l-v*k^2 = m*C) :
    let y := l*x+m*s
    let z := k*x+m*t
    a*y*z-v*x^2 = m*(x^2*A+a*(x*(s*k+t*l)+m*s*t)) ∧
    b*x*z-v*y^2 = m*(x^2*B+b*x*t-v*(2*l*x*s+m*s^2)) ∧
    c*x*y-v*z^2 = m*(x^2*C+c*x*s-v*(2*k*x*t+m*t^2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x^2*h₁
  · linear_combination x^2*h₂
  · linear_combination x^2*h₃

theorem trace_lift (a b c v l k m x s t B C U : ℤ)
    (hm : m = a*b*c-v^3) (h₂ : b*k-v*l^2 = m*B) (h₃ : c*l-v*k^2 = m*C)
    (hU : traceN v a b c 1 l k = m^2*U) :
    traceN v a b c x (l*x+m*s) (k*x+m*t) =
      m^2*(x^3*U + x^2*((k-3*a*c*B)*s+(l-3*a*b*C)*t) +
        x*(3*v*(a*c*l*s^2+a*b*k*t^2)-(2*a*b*c+v^3)*s*t) +
        m*v*(a*c*s^3+a*b*t^3)) := by
  unfold traceN at *
  linear_combination x^3*hU - 3*m*x^2*a*c*s*h₂ - 3*m*x^2*a*b*t*h₃ -
    m*x^2*(k*s+l*t)*hm

theorem square_divisor (p v u D A B C : ℤ) (hp : IsCoprime p v)
    (ha : p ∣ A) (hb : p ∣ B) (hu : p ∣ u)
    (hd : u^2-v^2*D=4*A*B*C) : p^2 ∣ D := by
  apply (hp.pow_left (m := 2)).pow_right (n := 2) |>.dvd_of_dvd_mul_left
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨t,rfl⟩ := hu
  refine ⟨t^2-4*x*y*C, ?_⟩
  linear_combination -hd

theorem two_test : ∀ r s : ZMod 16,
    (2*r)^2 ≠ (2*s+1)^2*8 ∧ (2*r)^2 ≠ (2*s+1)^2*12 := by decide

theorem even_excluded (v u D A B C : ℤ)
    (hv : IsCoprime 2 v) (ha : 2 ∣ A) (hb : 2 ∣ B) (hu : 2 ∣ u)
    (hd : u^2-v^2*D=4*A*B*C) :
    (D : ZMod 16) ≠ 8 ∧ (D : ZMod 16) ≠ 12 := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨r,rfl⟩ := hu
  have he : ¬ (2:ℤ) ∣ v := by
    rintro ⟨z,rfl⟩
    obtain ⟨p,q,h⟩ := hv
    rw [show q*(2*z) = 2*(q*z) by ring] at h
    omega
  obtain ⟨s,hs⟩ : ∃ s : ℤ, v = 2*s+1 := by exact ⟨v/2, by omega⟩
  rw [hs] at hd
  have cast := congrArg (Int.cast : ℤ → ZMod 16) hd
  have hzero : (16 : ZMod 16) = 0 := by decide
  rw [show 4*(2*a)*(2*b)*C = 16*(a*b*C) by ring] at cast
  push_cast at cast
  rw [hzero, zero_mul, sub_eq_zero] at cast
  constructor
  · intro e
    rw [e] at cast
    exact (two_test r s).1 cast
  · intro e
    rw [e] at cast
    exact (two_test r s).2 cast

/-- The lifted trace and three norms all lie in (x,m).
    At a prime p dividing m, the last premise follows from fundamentality. -/
theorem generates_at_prime (p m x v u D A B C : ℤ) (hm : p ∣ m) (hv : IsCoprime p v)
    (hL : ∀ z ∈ [u,A,B,C], ∃ a b : ℤ, z = x*a + m*b)
    (hd : u^2-v^2*D=4*A*B*C)
    (hf : p^2 ∣ D → p = 2 ∧ ((D : ZMod 16) = 8 ∨ (D : ZMod 16) = 12)) :
    ¬p ∣ x := by
  intro hx
  have hit : ∀ z ∈ [u,A,B,C], p ∣ z := by
    intro z hz
    obtain ⟨a,b,rfl⟩ := hL z hz
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hm _)
  have ha := hit A (by simp)
  have hb := hit B (by simp)
  have hu := hit u (by simp)
  obtain ⟨rfl,h⟩ := hf (square_divisor p v u D A B C hv ha hb hu hd)
  have he := even_excluded v u D A B C hv ha hb hu hd
  exact h.elim he.1 he.2

theorem overlap {G : Type*} [CommGroup G] (a b c w : G) (h : a*b*c=w^3)
    (ha : a=1) (hb : b=1) (hw : w=1) : c=1 ∧ a=w ∧ b=w ∧ c=w := by
  subst a b w
  simpa using h

theorem cube_pair {G : Type*} [CommGroup G] (a b c w x y z : G)
    (h : a*b*c=w^3) :
    (a*x^3 = w*x*y*z ∧ b*y^3 = w*x*y*z ∧ c*z^3 = w*x*y*z) ↔
      (a*x^3 = w*x*y*z ∧ (y/x)^3 = a/b) := by
  have q : (y/x)^3 = a/b ↔ b*y^3 = a*x^3 := by
    rw [div_pow, div_eq_div_iff_mul_eq_mul]
    simp [mul_comm]
  rw [q]
  constructor
  · rintro ⟨ha,hb,_⟩
    exact ⟨ha,hb.trans ha.symm⟩
  · rintro ⟨ha,hb⟩
    refine ⟨ha,hb.trans ha,?_⟩
    apply mul_left_cancel (a := a*x^3*(b*y^3))
    calc
      _ = (a*b*c)*(x^3*y^3*z^3) := by ac_rfl
      _ = (w*x*y*z)^3 := by rw [h]; simp only [mul_pow]; ac_rfl
      _ = _ := by rw [hb, ha, show (w*x*y*z)^3 = (w*x*y*z)*(w*x*y*z)*(w*x*y*z) by
        rw [pow_succ, pow_two]]

/-- In the union of the four bad conditions, any two force all four. -/
theorem union_count {G : Type*} [CommGroup G] [DecidableEq G]
    (a b c w : G) (h : a*b*c=w^3) :
    (if (a=w ∧ b=w ∧ c=w) ∨ (w=1 ∧ (a=1 ∨ b=1 ∨ c=1)) then (1 : ℤ) else 0) =
    (if a=w ∧ b=w ∧ c=w then (1 : ℤ) else 0) +
    (if w=1 ∧ a=1 then 1 else 0) + (if w=1 ∧ b=1 then 1 else 0) +
    (if w=1 ∧ c=1 then 1 else 0) - 3*(if w=1 ∧ a=1 ∧ b=1 then 1 else 0) := by
  by_cases hw : w = 1
  · subst w
    have h' : a*b*c = 1 := by simpa using h
    by_cases ha : a = 1
    · subst a
      by_cases hb : b = 1
      · subst b
        have hc : c = 1 := by simpa using h'
        simp [hc]
      have hc : c ≠ 1 := by
        intro e
        exact hb (by simpa [e] using h')
      simp [hb,hc]
    by_cases hb : b = 1
    · subst b
      have hc : c ≠ 1 := by
        intro e
        exact ha (by simpa [e] using h')
      simp [ha,hc]
    simp [ha,hb]
  simp [hw]

end Syxtek.UnitLines
