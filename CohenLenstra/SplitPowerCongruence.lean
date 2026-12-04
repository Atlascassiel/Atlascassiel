import SmallIdealClassEquality

/-! At a simple root modulo the ideal norm, all power divisibilities reduce to one. -/

namespace CohenLenstraWork.SplitPowerCongruence

open SmallIdealClassEquality QuadraticIntegralCoordinates

private def evalAt {d : ℤ} (r : ℤ) (z : A d) : ℤ := z.re + r*z.im

private theorem eval_mul {d m r : ℤ} (h : m ∣ r^2-U d*r+V d) (z w : A d) :
    evalAt r (z*w) ≡ evalAt r z * evalAt r w [ZMOD m] := by
  apply Int.modEq_iff_dvd.mpr
  have eq : evalAt r z * evalAt r w - evalAt r (z*w) =
      z.im*w.im*(r^2-U d*r+V d) := by
    simp only [evalAt,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    ring
  rw [eq]
  exact dvd_mul_of_dvd_right h _

private theorem eval_mul_power {d m r : ℤ} (h : m ∣ r^2-U d*r+V d)
    (z g : A d) (k : ℕ) :
    evalAt r (z*g^k) ≡ evalAt r z * (evalAt r g)^k [ZMOD m] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    exact (eval_mul h _ _).trans (ih.mul_right _)

private theorem coprime_congr {a b c : ℤ} (h : IsCoprime a b) (eq : a ∣ c-b) :
    IsCoprime a c := by
  obtain ⟨s,t,hst⟩ := h
  obtain ⟨j,hj⟩ := eq
  refine ⟨s-t*j,t,?_⟩
  linear_combination hst+t*hj

theorem simple_root_iff_discriminant {a t u v : ℤ} (h : a ∣ t^2+u*t+v) :
    IsCoprime a (2*t+u) ↔ IsCoprime a (u^2-4*v) := by
  obtain ⟨j,hj⟩ := h
  constructor
  · intro hc
    exact coprime_congr (hc.pow_right (n := 2)) ⟨-4*j,by linear_combination -4*hj⟩
  · intro hc
    apply (IsCoprime.pow_right_iff (m := 2) (by decide)).mp
    exact coprime_congr hc ⟨4*j,by linear_combination 4*hj⟩

/-- Lift the chosen simple root of the quadratic polynomial to every power of the modulus. -/
theorem lift_conjugate_root (a t u v : ℤ) (h : a ∣ t^2+u*t+v)
    (simpleRoot : IsCoprime a (2*t+u)) (n : ℕ) :
    ∃ r : ℤ, a ∣ r-(t+u) ∧ a^(n+1) ∣ r^2-u*r+v := by
  induction n with
  | zero =>
    refine ⟨t+u,by simp,?_⟩
    simpa [show (t+u)^2-u*(t+u)+v = t^2+u*t+v by ring] using h
  | succ n ih =>
    obtain ⟨r,⟨j,hj⟩,⟨q,hq⟩⟩ := ih
    have hd : IsCoprime a (2*r-u) := coprime_congr simpleRoot
      ⟨2*j,by linear_combination 2*hj⟩
    obtain ⟨s,b,hs⟩ := hd
    let c := -b*q
    have hc : q+c*(2*r-u) = a*(s*q) := by
      dsimp [c]
      linear_combination -q*hs
    refine ⟨r+a^(n+1)*c,⟨j+a^n*c,?_⟩,⟨s*q+a^n*c^2,?_⟩⟩
    · rw [pow_succ]
      linear_combination hj
    · calc
        (r+a^(n+1)*c)^2-u*(r+a^(n+1)*c)+v =
            (r^2-u*r+v)+a^(n+1)*(c*(2*r-u)+a^(n+1)*c^2) := by ring
        _ = a^(n+1)*(q+c*(2*r-u)+a^(n+1)*c^2) := by rw [hq]; ring
        _ = _ := by rw [hc,pow_succ a (n+1),pow_succ a n]; ring

/-- At a lifted simple root, all the power-generator divisibilities are one linear congruence. -/
theorem power_fits_iff_one_congruence {d : ℤ} (I : Primitive d) (n : ℕ) (r x y : ℤ)
    (simpleRoot : IsCoprime (I.a : ℤ) (2*I.t+U d))
    (base : (I.a : ℤ) ∣ r-(I.t+U d))
    (root : (I.a : ℤ)^n ∣ r^2-U d*r+V d) :
    powerFits I n x y ↔ (I.a : ℤ)^n ∣ x+r*y := by
  let a : ℤ := I.a
  let z : A d := ⟨x,y⟩
  let g : A d := ⟨I.t,1⟩
  let s := U d-r
  obtain ⟨j,hj⟩ := base
  have factor : IsCoprime a (I.t+r) := coprime_congr simpleRoot ⟨j,by dsimp [a]; linear_combination hj⟩
  have sep : IsCoprime a (r-s) := coprime_congr simpleRoot ⟨2*j,by dsimp [a,s]; linear_combination 2*hj⟩
  have other : a ∣ I.t+s := ⟨-j,by dsimp [a,s]; linear_combination -hj⟩
  have otherRoot : a^n ∣ s^2-U d*s+V d := by
    have eq : s^2-U d*s+V d = r^2-U d*r+V d := by dsimp [s]; ring
    rw [eq]
    exact root
  have eg (l : ℤ) : evalAt l g = I.t+l := by simp [evalAt,g]
  have ez (l : ℤ) : evalAt l z = x+l*y := rfl
  constructor
  · intro hf
    obtain ⟨hre,him⟩ := hf n le_rfl
    have both : a^n ∣ evalAt r (z*g^n) := dvd_add hre (dvd_mul_of_dvd_right him r)
    have prod := (eval_mul_power root z g n).dvd_iff.mp both
    rw [eg,ez] at prod
    exact factor.pow.dvd_of_dvd_mul_right prod
  · intro hz k hk
    let w := z*g^k
    have pk : a^k ∣ a^n := pow_dvd_pow a hk
    have first : a^k ∣ evalAt r w := by
      apply (eval_mul_power (pk.trans root) z g k).dvd_iff.mpr
      exact dvd_mul_of_dvd_left (pk.trans hz) _
    have second : a^k ∣ evalAt s w := by
      apply (eval_mul_power (pk.trans otherRoot) z g k).dvd_iff.mpr
      rw [eg]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd other k) _
    have diff : a^k ∣ (r-s)*w.im := by
      have eq : evalAt r w - evalAt s w = (r-s)*w.im := by unfold evalAt; ring
      rw [← eq]
      exact dvd_sub first second
    have im : a^k ∣ w.im := sep.pow_left.dvd_of_dvd_mul_left diff
    have re : a^k ∣ w.re := by
      have eq : evalAt r w - r*w.im = w.re := by unfold evalAt; ring
      rw [← eq]
      exact dvd_sub first (dvd_mul_of_dvd_right im r)
    exact ⟨re,im⟩

/-- For a primitive ideal with simple residual root, the class-power test uses one congruence. -/
theorem class_power_iff_lifted_norm {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (hd : d < 0) (I : Primitive d) (simpleRoot : IsCoprime (I.a : ℤ) (2*I.t+U d))
    (n : ℕ) : ∃ r : ℤ, (I.a : ℤ) ∣ r-(I.t+U d) ∧
      (I.a : ℤ)^(n+1) ∣ r^2-U d*r+V d ∧
      ((ClassGroup.mk0 I.ideal)^(n+1)=1 ↔ ∃ x y : ℤ,
        normValue (U d) (V d) x y = (I.a : ℤ)^(n+1) ∧ (I.a : ℤ)^(n+1) ∣ x+r*y) := by
  obtain ⟨r,hb,hr⟩ := lift_conjugate_root I.a I.t (U d) (V d) I.root simpleRoot n
  refine ⟨r,hb,hr,?_⟩
  rw [pow_eq_one_iff hd]
  simp_rw [power_fits_iff_one_congruence I (n+1) r _ _ simpleRoot hb hr]

private theorem excludes_scalar {z N : ℤ} (hN : 1 < N) (eq : z^2=N) (div : N ∣ z) : False := by
  obtain ⟨k,rfl⟩ := div
  have hk : k ≠ 0 := by intro hk; simp [hk] at eq; omega
  have ks : 1 ≤ k^2 := by have := sq_pos_of_ne_zero hk; omega
  nlinarith only [eq,mul_nonneg (sq_nonneg N) (sub_nonneg.mpr ks),
    mul_pos (by omega : 0 < N) (by omega : 0 < N-1)]

/-- Every nonunit simple-root ideal whose n-th power is principal has 4a^n at least |D|. -/
theorem discriminant_le_four_norm_power {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (hd : d < 0) (I : Primitive d) (ha : 1 < I.a)
    (simpleRoot : IsCoprime (I.a : ℤ) (2*I.t+U d))
    (n : ℕ) (killed : (ClassGroup.mk0 I.ideal)^(n+1)=1) :
    4*V d-(U d)^2 ≤ 4*(I.a : ℤ)^(n+1) := by
  obtain ⟨r,_,_,criterion⟩ := class_power_iff_lifted_norm hd I simpleRoot n
  obtain ⟨x,y,hn,hl⟩ := criterion.mp killed
  have big : 1 < (I.a : ℤ)^(n+1) := one_lt_pow₀ (by exact_mod_cast ha) (Nat.succ_ne_zero n)
  have hy : y ≠ 0 := by
    intro h
    subst y
    exact excludes_scalar big (by simpa [normValue] using hn) (by simpa using hl)
  have ys : 1 ≤ y^2 := by have := sq_pos_of_ne_zero hy; omega
  have hdpos := abs_discriminant_pos hd
  nlinarith only [square_identity (U d) (V d) x y,hn,sq_nonneg (2*x+U d*y),
    mul_nonneg hdpos.le (sub_nonneg.mpr ys)]

end CohenLenstraWork.SplitPowerCongruence
