module

public import IdealPowerRigidity
public import SmallPowerSeparation
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! An odd-power discriminant bound in any imaginary quadratic maximal order in integral coordinates. -/

public section

namespace CohenLenstraWork.QuadraticOddPowerBound

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
variable [Module.Free ℤ R] [Module.Finite ℤ R]
variable {u v : ℤ}

omit [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R] [Module.Finite ℤ R] in
theorem coordinate_norm (e : QuadraticAlgebra ℤ (-v) u ≃+* R) (x y : ℤ) :
    Algebra.norm ℤ (e ⟨x,y⟩) = x^2 + u*x*y + v*y^2 := by
  let f : QuadraticAlgebra ℤ (-v) u ≃ₐ[ℤ] R := AlgEquiv.ofRingEquiv (f := e) (by simp)
  change Algebra.norm ℤ (f ⟨x,y⟩) = _
  rw [Algebra.norm_eq_of_algEquiv]
  change (DistribSMul.toLinearMap ℤ _ (⟨x,y⟩ : QuadraticAlgebra ℤ (-v) u)).det = _
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm,QuadraticAlgebra.norm_def]
  change x*x+u*x*y-(-v)*y*y = _
  ring

omit [CharZero R] in
/-- A generator below the discriminant threshold is a rational integer. -/
theorem scalar_generator (e : QuadraticAlgebra ℤ (-v) u ≃+* R) (I : (Ideal R)⁰)
    {a n : ℕ} (hN : Ideal.absNorm (I : Ideal R) = a) (hq : 0 < 4*v-u^2)
    (killed : (ClassGroup.mk0 I)^n=1) (small : 4*(a : ℤ)^n < 4*v-u^2) :
    ∃ x : ℤ, (I : Ideal R)^n = Ideal.span {(x : R)} ∧ x^2=(a : ℤ)^n := by
  have principal : ((I : Ideal R)^n).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (I^n).property).mp (by
      change ClassGroup.mk0 (I^n)=1
      rw [map_pow]
      exact killed)
  obtain ⟨⟨z,hz⟩⟩ := principal
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
  have normEq := congrArg Ideal.absNorm hz
  change Ideal.absNorm ((I : Ideal R)^n) = Ideal.absNorm (Ideal.span {e ⟨x,y⟩}) at normEq
  rw [map_pow,hN,Ideal.absNorm_span_singleton,coordinate_norm] at normEq
  have id : (2*x+u*y)^2+(4*v-u^2)*y^2=4*(x^2+u*x*y+v*y^2) := by ring
  have nn : 0 ≤ x^2+u*x*y+v*y^2 := by
    nlinarith only [id,sq_nonneg (2*x+u*y),mul_nonneg hq.le (sq_nonneg y)]
  have nonabs := congrArg (fun k : ℕ => (k : ℤ)) normEq.symm
  simp only [Int.natCast_natAbs,abs_of_nonneg nn,Nat.cast_pow] at nonabs
  have y0 := SmallPowerSeparation.scalar_of_small_norm small hq (id.trans (congrArg (4*·) nonabs))
  subst y
  have scalar : (⟨x,0⟩ : QuadraticAlgebra ℤ (-v) u) = (x : QuadraticAlgebra ℤ (-v) u) := by
    apply QuadraticAlgebra.ext <;> simp
  rw [scalar,map_intCast] at hz
  exact ⟨x,hz,by simpa using nonabs⟩

set_option maxHeartbeats 800000 in
/-- Any sufficiently small principal power has square class equal to one. -/
theorem square_class_of_small_power (e : QuadraticAlgebra ℤ (-v) u ≃+* R) (I : (Ideal R)⁰)
    {a n : ℕ} (hN : Ideal.absNorm (I : Ideal R) = a) (ha : 0 < a) (hn : 0 < n)
    (hq : 0 < 4*v-u^2) (killed : (ClassGroup.mk0 I)^n=1)
    (small : 4*(a : ℤ)^n < 4*v-u^2) : (ClassGroup.mk0 I)^2=1 := by
  obtain ⟨x,he,hs⟩ := scalar_generator e I hN hq killed small
  have castEq : (x : R)^2 = (a : R)^n := by exact_mod_cast hs
  have result : (I : Ideal R)^2 = Ideal.span {(a : R)} :=
    IdealPowerRigidity.square_of_principal_power (I := (I : Ideal R)) (x := (x : R)) (a := (a : R)) hn
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property) (Nat.cast_ne_zero.mpr ha.ne') he castEq
  let J : (Ideal R)⁰ := I^2
  have pJ : (J : Ideal R).IsPrincipal := ⟨⟨(a : R),result⟩⟩
  have cJ : ClassGroup.mk0 J = 1 :=
    (ClassGroup.mk0_eq_one_iff (R := R) (I := (J : Ideal R)) J.property).mpr pJ
  exact (map_pow ClassGroup.mk0 I 2).symm.trans cJ

/-- An odd-power relation below the threshold forces the class itself to be trivial. -/
theorem small_odd_power_is_principal (e : QuadraticAlgebra ℤ (-v) u ≃+* R) (I : (Ideal R)⁰)
    {a n : ℕ} (hN : Ideal.absNorm (I : Ideal R) = a) (ha : 0 < a) (hq : 0 < 4*v-u^2)
    (odd : Odd n) (killed : (ClassGroup.mk0 I)^n=1) (small : 4*(a : ℤ)^n < 4*v-u^2) :
    ClassGroup.mk0 I=1 := by
  obtain ⟨k,rfl⟩ := odd
  have sq := square_class_of_small_power e I hN ha (show 0 < 2*k+1 by omega) hq killed small
  rw [pow_succ,pow_mul,sq,one_pow,one_mul] at killed
  exact killed

omit [CharZero R] in
/-- An ideal containing t+ω is primitive. If it is principal with norm a>1, then |D|≤4a. -/
theorem primitive_principal_bound (e : QuadraticAlgebra ℤ (-v) u ≃+* R) (I : (Ideal R)⁰)
    {a : ℕ} (hN : Ideal.absNorm (I : Ideal R) = a) (ha : 1 < a) (hq : 0 < 4*v-u^2)
    {t : ℤ} (member : e ⟨t,1⟩ ∈ (I : Ideal R)) (principal : ClassGroup.mk0 I=1) :
    4*v-u^2 ≤ 4*(a : ℤ) := by
  by_contra! small
  obtain ⟨x,he,hs⟩ := scalar_generator e I hN hq (n:=1) (by simpa using principal) (by simpa using small)
  rw [pow_one] at he hs
  rw [he] at member
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp member
  obtain ⟨w,rfl⟩ := e.surjective z
  have hx : e (x : QuadraticAlgebra ℤ (-v) u) = (x : R) := map_intCast e x
  rw [← hx,← map_mul] at hz
  have him := congrArg QuadraticAlgebra.im (e.injective hz)
  have unit : x*w.im=1 := by simpa [QuadraticAlgebra.im_mul] using him.symm
  have big : 1 < (a : ℤ) := by exact_mod_cast ha
  rcases Int.eq_one_or_neg_one_of_mul_eq_one unit with h | h <;> rw [h] at hs <;> norm_num at hs <;> omega

/-- Every odd-order relation on a primitive class of norm a>1 satisfies |D|≤4a^n. -/
theorem odd_power_discriminant_bound (e : QuadraticAlgebra ℤ (-v) u ≃+* R) (I : (Ideal R)⁰)
    {a n : ℕ} (hN : Ideal.absNorm (I : Ideal R) = a) (ha : 1 < a) (hq : 0 < 4*v-u^2)
    {t : ℤ} (member : e ⟨t,1⟩ ∈ (I : Ideal R)) (odd : Odd n) (killed : (ClassGroup.mk0 I)^n=1) :
    4*v-u^2 ≤ 4*(a : ℤ)^n := by
  by_contra! small
  have pos : 0 < a := by omega
  have principal := small_odd_power_is_principal e I hN pos hq odd killed small
  have first := primitive_principal_bound e I hN ha hq member principal
  obtain ⟨k,rfl⟩ := odd
  have one : 1 ≤ (a : ℤ) := by exact_mod_cast pos
  have mono := pow_le_pow_right₀ one (show 1 ≤ 2*k+1 by omega)
  rw [pow_one] at mono
  linarith

/-- Distinct small ideal classes have distinct odd powers. Jbar represents the inverse of J. -/
theorem powers_separate_small_classes (e : QuadraticAlgebra ℤ (-v) u ≃+* R)
    (I J Jbar : (Ideal R)⁰) {a b n : ℕ} (hI : Ideal.absNorm (I : Ideal R) = a)
    (hJbar : Ideal.absNorm (Jbar : Ideal R) = b) (ha : 0 < a) (hb : 0 < b)
    (invJ : ClassGroup.mk0 Jbar = (ClassGroup.mk0 J)⁻¹) (hq : 0 < 4*v-u^2) (odd : Odd n)
    (small : 4*((a : ℤ)*b)^n < 4*v-u^2) (same : (ClassGroup.mk0 I)^n=(ClassGroup.mk0 J)^n) :
    ClassGroup.mk0 I=ClassGroup.mk0 J := by
  let L : (Ideal R)⁰ := I*Jbar
  have hN : Ideal.absNorm (L : Ideal R) = a*b := by
    change Ideal.absNorm ((I : Ideal R)*(Jbar : Ideal R)) = _
    rw [map_mul,hI,hJbar]
  have cls : ClassGroup.mk0 L = ClassGroup.mk0 I * (ClassGroup.mk0 J)⁻¹ := by
    change ClassGroup.mk0 (I*Jbar) = _
    rw [map_mul,invJ]
  have killed : (ClassGroup.mk0 L)^n = 1 := by rw [cls,mul_pow,inv_pow,same,mul_inv_cancel]
  have one := small_odd_power_is_principal e L hN (Nat.mul_pos ha hb) hq odd killed (by simpa using small)
  exact mul_inv_eq_one.mp (cls.symm.trans one)

/-- A set of distinct n-th powers gives an upper bound for the size of the n-power kernel. -/
theorem torsion_card_bound {G T : Type*} [CommGroup G] [Finite G] [Finite T]
    (g : T → G) (n : ℕ) (sep : Function.Injective (fun i => (g i)^n)) :
    Nat.card T * Nat.card {x : G // x^n=1} ≤ Nat.card G := by
  let f : T × {x : G // x^n=1} → G := fun z => g z.1 * z.2.val
  have injective : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change g i*x.val = g j*y.val at h
    have pw := congrArg (fun z : G => z^n) h
    simp only [mul_pow,x.property,y.property,mul_one] at pw
    have ij := sep pw
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f injective

/-- Pairwise separation in a finite family of ideal classes bounds odd torsion in the field. -/
theorem small_ideal_torsion_card_bound {T : Type*} [Finite T] [Finite (ClassGroup R)]
    (e : QuadraticAlgebra ℤ (-v) u ≃+* R) (I Jbar : T → (Ideal R)⁰) (a : T → ℕ)
    (hI : ∀ i, Ideal.absNorm (I i : Ideal R) = a i)
    (hbar : ∀ i, Ideal.absNorm (Jbar i : Ideal R) = a i)
    (inverse : ∀ i, ClassGroup.mk0 (Jbar i) = (ClassGroup.mk0 (I i))⁻¹)
    (distinct : Function.Injective (fun i => ClassGroup.mk0 (I i)))
    (pos : ∀ i, 0 < a i) (hq : 0 < 4*v-u^2) {n : ℕ} (odd : Odd n)
    (small : ∀ i j, i ≠ j → 4*((a i : ℤ)*a j)^n < 4*v-u^2) :
    Nat.card T * Nat.card {x : ClassGroup R // x^n=1} ≤ Nat.card (ClassGroup R) := by
  apply torsion_card_bound (fun i => ClassGroup.mk0 (I i)) n
  intro i j h
  by_contra different
  exact different (distinct (powers_separate_small_classes e (I i) (I j) (Jbar j)
    (hI i) (hbar j) (pos i) (pos j) (inverse j) hq odd (small i j different) h))

end CohenLenstraWork.QuadraticOddPowerBound
