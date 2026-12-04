import QuadraticFieldDiscriminant
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Norm.Basic

/-! An integer test for equality of ideal classes in the registered quadratic field. -/

namespace CohenLenstraWork.SmallIdealClassEquality

open NumberField QuadraticIdealLattice QuadraticIntegralCoordinates
open scoped NumberField nonZeroDivisors

/-- Any specified nonzero element of the second ideal clears a denominator. -/
theorem fixed_denominator {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J : (Ideal R)⁰) {b : R} (hb : b ≠ 0) (hbJ : b ∈ (J : Ideal R)) :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔
      ∃ z : R, z ≠ 0 ∧ Ideal.span {z} * (J : Ideal R) = Ideal.span {b} * (I : Ideal R) := by
  constructor
  · intro h
    obtain ⟨s,t,hs,ht,hst⟩ := ClassGroup.mk0_eq_mk0_iff.mp h.symm
    have hsb : s*b ∈ Ideal.span {t} * (I : Ideal R) :=
      hst ▸ Ideal.mem_span_singleton_mul.mpr ⟨b,hbJ,rfl⟩
    obtain ⟨z,_,htz⟩ := Ideal.mem_span_singleton_mul.mp hsb
    refine ⟨z,fun hz => (mul_ne_zero hs hb) (by simpa [hz] using htz.symm),?_⟩
    apply (Ideal.span_singleton_mul_right_inj ht).mp
    calc
      _ = Ideal.span {t*z} * (J : Ideal R) := by rw [← mul_assoc,Ideal.span_singleton_mul_span_singleton]
      _ = Ideal.span {b} * (Ideal.span {s} * (J : Ideal R)) := by
        rw [htz,mul_comm s b,← Ideal.span_singleton_mul_span_singleton,mul_assoc]
      _ = _ := by rw [hst]; ac_rfl
  · rintro ⟨z,hz,h⟩
    exact (ClassGroup.mk0_eq_mk0_iff.mpr ⟨z,b,hz,hb,h⟩).symm

def normValue (u v x y : ℤ) : ℤ := x^2 + u*x*y + v*y^2

theorem square_identity (u v x y : ℤ) :
    4*normValue u v x y = (2*x+u*y)^2+(4*v-u^2)*y^2 := by
  unfold normValue
  ring

private theorem norm_nonneg {u v : ℤ} (hd : 0 < 4*v-u^2) (x y : ℤ) :
    0 ≤ normValue u v x y := by
  nlinarith only [square_identity u v x y, sq_nonneg (2*x+u*y),mul_nonneg hd.le (sq_nonneg y)]

/-- The two-coordinate norm in the actual number ring. -/
theorem field_norm (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (x y : ℤ) :
    Algebra.norm ℤ (ringOfIntegersEquiv d (⟨x,y⟩ : A d)) = normValue (U d) (V d) x y := by
  let e : A d ≃ₐ[ℤ] 𝓞 (K d) := AlgEquiv.ofRingEquiv (f := ringOfIntegersEquiv d) (by simp)
  change Algebra.norm ℤ (e (⟨x,y⟩ : A d)) = _
  rw [Algebra.norm_eq_of_algEquiv]
  let basis := QuadraticAlgebra.basis (-(V d)) (U d)
  have zeroCol : basis 0 = (1 : A d) := by
    apply basis.repr.injective
    ext i
    rw [Module.Basis.repr_self]
    fin_cases i <;> simp [basis] <;> rfl
  have oneCol : basis 1 = (⟨0,1⟩ : A d) := by
    apply basis.repr.injective
    ext i
    rw [Module.Basis.repr_self]
    fin_cases i <;> simp [basis]
  rw [Algebra.norm_eq_matrix_det basis,Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,zeroCol,oneCol,mul_one]
  simp [basis,normValue]
  ring

structure Primitive (d : ℤ) where
  a : ℕ
  t : ℤ
  positive : 0 < a
  root : (a : ℤ) ∣ t^2 + U d*t + V d

variable {d : ℤ}

private theorem Primitive.closed (I : Primitive d) : stable (U d) (V d) I.a I.t 1 := by
  apply (stable_iff _ _ _ _ _ (by exact_mod_cast I.positive.ne') one_ne_zero).mpr
  exact ⟨I.a,I.t,by simp,by simp,I.root⟩

private def Primitive.raw (I : Primitive d) : Ideal (A d) :=
  asIdeal (U d) (V d) I.a I.t 1 I.closed

private theorem raw_mem (I : Primitive d) (x y : ℤ) :
    (⟨x,y⟩ : A d) ∈ I.raw ↔ (I.a : ℤ) ∣ x-I.t*y := by
  change member I.a I.t 1 x y ↔ _
  constructor
  · rintro ⟨i,j,hx,hy⟩
    have eqj : y = j := by simpa using hy
    exact ⟨i,by rw [hx,eqj]; ring⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,y,by linarith,by simp⟩

variable [Fact (Squarefree d)] [Fact (d ≠ 1)]

private noncomputable def Primitive.image (I : Primitive d) : Ideal (𝓞 (K d)) :=
  I.raw.map (ringOfIntegersEquiv d).toRingHom

private theorem image_mem (I : Primitive d) (x y : ℤ) :
    ringOfIntegersEquiv d (⟨x,y⟩ : A d) ∈ I.image ↔ (I.a : ℤ) ∣ x-I.t*y := by
  change (⟨x,y⟩ : A d) ∈ (I.raw.map (ringOfIntegersEquiv d).toRingHom).comap
    (ringOfIntegersEquiv d).toRingHom ↔ _
  rw [Ideal.comap_map_of_bijective (ringOfIntegersEquiv d).toRingHom (ringOfIntegersEquiv d).bijective]
  exact raw_mem I x y

private def scalar (d : ℤ) (x : ℤ) : A d := ⟨x,0⟩

private theorem scalar_ne {x : ℤ} (hx : x ≠ 0) :
    ringOfIntegersEquiv d (scalar d x) ≠ 0 := by
  rw [map_ne_zero_iff _ (ringOfIntegersEquiv d).injective]
  exact fun h => hx (congrArg QuadraticAlgebra.re h)

noncomputable def Primitive.ideal (I : Primitive d) : (Ideal (𝓞 (K d)))⁰ :=
  ⟨I.image,mem_nonZeroDivisors_iff_ne_zero.mpr <| by
    have h := (image_mem I I.a 0).mpr (by simp)
    intro hz
    rw [hz] at h
    exact (scalar_ne (d := d) (x := I.a) (by exact_mod_cast I.positive.ne')) h⟩

theorem ideal_norm (I : Primitive d) : Ideal.absNorm (I.ideal : Ideal (𝓞 (K d))) = I.a := by
  change Nat.card (𝓞 (K d) ⧸ I.image) = _
  rw [← Nat.card_congr (Ideal.quotientEquiv I.raw I.image (ringOfIntegersEquiv d) rfl).toEquiv]
  simpa only [Primitive.raw,Nat.cast_one,mul_one] using
    quotient_card (U d) (V d) I.t I.a 1 I.positive Nat.one_pos I.closed

private theorem scaled_mem (I : Primitive d) (b X Y : ℤ) :
    ringOfIntegersEquiv d (⟨X,Y⟩ : A d) ∈
      Ideal.span {ringOfIntegersEquiv d (scalar d b)} * (I.ideal : Ideal (𝓞 (K d))) ↔
      b ∣ Y ∧ (I.a : ℤ)*b ∣ X-I.t*Y := by
  let e := ringOfIntegersEquiv d
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨z,hz,heq⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
    have eqv : scalar d b * (⟨i,j⟩ : A d) = ⟨X,Y⟩ := e.injective (by simpa [e] using heq)
    have ex : b*i = X := by simpa [scalar] using congrArg QuadraticAlgebra.re eqv
    have ey : b*j = Y := by simpa [scalar] using congrArg QuadraticAlgebra.im eqv
    obtain ⟨k,hk⟩ := (image_mem I i j).mp hz
    exact ⟨⟨j,ey.symm⟩,⟨k,by rw [← ex,← ey]; linear_combination b*hk⟩⟩
  · rintro ⟨⟨j,hy⟩,⟨i,hx⟩⟩
    let z : A d := ⟨I.a*i+I.t*j,j⟩
    refine ⟨e z,(image_mem I _ _).mpr ⟨i,by ring⟩,?_⟩
    change e (scalar d b) * e z = e _
    rw [← map_mul]
    apply congrArg e
    apply QuadraticAlgebra.ext
    · simp [scalar,z]
      rw [hy] at hx
      linarith only [hx]
    · simpa [scalar,z] using hy.symm

private theorem generators_test (J : Primitive d) (z : 𝓞 (K d)) (H : Ideal (𝓞 (K d))) :
    Ideal.span {z} * (J.ideal : Ideal (𝓞 (K d))) ≤ H ↔
      z*ringOfIntegersEquiv d (scalar d J.a) ∈ H ∧
      z*ringOfIntegersEquiv d (⟨J.t,1⟩ : A d) ∈ H := by
  let e := ringOfIntegersEquiv d
  rw [Ideal.span_singleton_mul_le_iff]
  constructor
  · intro h
    exact ⟨h _ ((image_mem J _ _).mpr (by simp)),h _ ((image_mem J _ _).mpr (by simp))⟩
  · rintro ⟨h₀,h₁⟩ w hw
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective w
    obtain ⟨i,hi⟩ := (image_mem J x y).mp hw
    have hx : (⟨x,y⟩ : A d) = scalar d i * scalar d J.a +
        scalar d y * (⟨J.t,1⟩ : A d) := by
      apply QuadraticAlgebra.ext <;> simp [scalar]
      linarith
    change z*e _ ∈ H
    rw [hx,map_add,map_mul,map_mul,mul_add]
    have h := H.add_mem (H.mul_mem_left (e (scalar d i)) h₀) (H.mul_mem_left (e (scalar d y)) h₁)
    convert h using 1
    dsimp [e]
    ac_rfl

/-- The three divisibilities obtained from the two generators of the second ideal. -/
def fits (u v a t b s x y : ℤ) : Prop :=
  a ∣ x-t*y ∧ b ∣ x+(s+u)*y ∧ a*b ∣ s*x-v*y-t*(x+(s+u)*y)

private theorem inclusion_iff (I J : Primitive d) (x y : ℤ) :
    Ideal.span {ringOfIntegersEquiv d (⟨x,y⟩ : A d)} * (J.ideal : Ideal (𝓞 (K d))) ≤
      Ideal.span {ringOfIntegersEquiv d (scalar d J.a)} * (I.ideal : Ideal (𝓞 (K d))) ↔
      fits (U d) (V d) I.a I.t J.a J.t x y := by
  let e := ringOfIntegersEquiv d
  let z : A d := ⟨x,y⟩
  let B := scalar d J.a
  let S : A d := ⟨J.t,1⟩
  have hB : e B ≠ 0 := scalar_ne (by exact_mod_cast J.positive.ne')
  have first : e z * e B ∈ Ideal.span {e B} * (I.ideal : Ideal (𝓞 (K d))) ↔
      (I.a : ℤ) ∣ x-I.t*y := by
    rw [mul_comm (e z) (e B),Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨w,hw,h⟩
      exact (image_mem I x y).mp ((mul_left_cancel₀ hB h) ▸ hw)
    · intro h
      exact ⟨e z,(image_mem I x y).mpr h,rfl⟩
  have second : z*S = (⟨J.t*x-V d*y,x+(J.t+U d)*y⟩ : A d) := by
    apply QuadraticAlgebra.ext <;> simp [z,S] <;> ring
  rw [generators_test]
  change (_ ∧ e z * e S ∈ _) ↔ _
  rw [first,← map_mul,second,scaled_mem]
  rfl

private theorem equal_of_norm {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {L H : Ideal R} (h : L ≤ H)
    (same : Ideal.absNorm L = Ideal.absNorm H) (hn : Ideal.absNorm H ≠ 0) : L = H := by
  obtain ⟨T,hT⟩ := Ideal.dvd_iff_le.mpr h
  have one : Ideal.absNorm T = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    simpa only [mul_one,map_mul,hT] using same
  rw [hT,Ideal.absNorm_eq_one_iff.mp one,Ideal.mul_top]

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem abs_discriminant_pos (hd : d < 0) : 0 < 4*V d-(U d)^2 := by
  by_cases h : d%4=1
  · simp [U,V,h]
    omega
  · simp [U,V,h]
    omega

private theorem norm_and_inclusion (hd : d < 0) (L H : (Ideal (𝓞 (K d)))⁰)
    (k n : ℕ) (hk : 0 < k) (hnat : 0 < n)
    (hL : Ideal.absNorm (L : Ideal (𝓞 (K d))) = k)
    (hH : Ideal.absNorm (H : Ideal (𝓞 (K d))) = n)
    (hmem : ringOfIntegersEquiv d (scalar d n) ∈ (H : Ideal (𝓞 (K d)))) :
    ClassGroup.mk0 L = ClassGroup.mk0 H ↔
      ∃ x y : ℤ, normValue (U d) (V d) x y = (k : ℤ)*n ∧
        Ideal.span {ringOfIntegersEquiv d (⟨x,y⟩ : A d)} * (H : Ideal (𝓞 (K d))) ≤
        Ideal.span {ringOfIntegersEquiv d (scalar d n)} * (L : Ideal (𝓞 (K d))) := by
  let e := ringOfIntegersEquiv d
  let B := scalar d n
  have nb : Ideal.absNorm (Ideal.span {e B}) = n*n := by
    rw [Ideal.absNorm_span_singleton]
    change (Algebra.norm ℤ (ringOfIntegersEquiv d (⟨(n : ℤ),0⟩ : A d))).natAbs = _
    rw [field_norm]
    simp [normValue,pow_two,Int.natAbs_mul]
  have hn : Ideal.absNorm (Ideal.span {e B} * (L : Ideal (𝓞 (K d)))) ≠ 0 := by
    rw [map_mul,nb,hL]
    exact mul_ne_zero (mul_ne_zero hnat.ne' hnat.ne') hk.ne'
  have product (x y : ℤ) :
      Ideal.absNorm (Ideal.span {e (⟨x,y⟩ : A d)} * (H : Ideal (𝓞 (K d)))) =
        Ideal.absNorm (Ideal.span {e B} * (L : Ideal (𝓞 (K d)))) ↔
        normValue (U d) (V d) x y = (k : ℤ)*n := by
    rw [map_mul,map_mul,hH,hL,nb,Ideal.absNorm_span_singleton]
    change (Algebra.norm ℤ (ringOfIntegersEquiv d (⟨x,y⟩ : A d))).natAbs * n = _ ↔ _
    rw [field_norm,show n*n*k = k*n*n by ring,mul_left_inj' hnat.ne']
    rw [← Nat.cast_inj (R := ℤ),Int.natCast_natAbs,abs_of_nonneg (norm_nonneg (abs_discriminant_pos hd) x y)]
    simp
  rw [fixed_denominator L H (b := e B) (scalar_ne (by exact_mod_cast hnat.ne')) hmem]
  constructor
  · rintro ⟨z,_,h⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    exact ⟨x,y,(product x y).mp (congrArg Ideal.absNorm h),h.le⟩
  · rintro ⟨x,y,hxy,hfit⟩
    have same := (product x y).mpr hxy
    refine ⟨e (⟨x,y⟩ : A d),?_,equal_of_norm hfit same hn⟩
    intro hz
    exact hn (by simpa [hz] using same.symm)

/-- Class equality in the site's field is equivalent to an integer norm equation
and three divisibilities. The ideals may have arbitrary positive norm. -/
theorem class_eq_iff (hd : d < 0) (I J : Primitive d) :
    ClassGroup.mk0 I.ideal = ClassGroup.mk0 J.ideal ↔
      ∃ x y : ℤ, normValue (U d) (V d) x y = (I.a : ℤ)*J.a ∧
        fits (U d) (V d) I.a I.t J.a J.t x y := by
  rw [norm_and_inclusion hd I.ideal J.ideal I.a J.a I.positive J.positive
    (ideal_norm I) (ideal_norm J) ((image_mem J _ _).mpr (by simp))]
  simp_rw [inclusion_iff]

/-- Below the product bound there are only three possible vertical coordinates.
Each leaves one square test, two signs and the generator divisibilities. -/
theorem class_eq_iff_three_rows (hd : d < 0) (I J : Primitive d)
    (short : (I.a : ℤ)*J.a < 4*V d-(U d)^2) :
    ClassGroup.mk0 I.ideal = ClassGroup.mk0 J.ideal ↔
      ∃ x y : ℤ, (y = -1 ∨ y = 0 ∨ y = 1) ∧
        (2*x+U d*y)^2 = 4*(I.a : ℤ)*J.a-(4*V d-(U d)^2)*y^2 ∧
        fits (U d) (V d) I.a I.t J.a J.t x y := by
  rw [class_eq_iff hd]
  constructor
  · rintro ⟨x,y,hn,hfit⟩
    have id := square_identity (U d) (V d) x y
    rw [hn] at id
    have small : y^2 < 4 := by
      by_contra! h
      nlinarith only [id,short,sq_nonneg (2*x+U d*y),
        mul_le_mul_of_nonneg_left h (abs_discriminant_pos hd).le]
    have rows : y = -1 ∨ y = 0 ∨ y = 1 := by
      by_contra! h
      rcases le_or_gt y (-2) with low | high
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (a := y+2) (b := y-2) (by omega) (by omega)]
      · nlinarith [mul_nonneg (a := y+2) (b := y-2) (by omega) (by omega)]
    exact ⟨x,y,rows,by linarith only [id],hfit⟩
  · rintro ⟨x,y,_,hs,hfit⟩
    exact ⟨x,y,by linarith only [hs,square_identity (U d) (V d) x y],hfit⟩

/-- Removing integer content preserves the class and weakly decreases the norm. -/
theorem primitive_representative (L : (Ideal (𝓞 (K d)))⁰) :
    ∃ I : Primitive d, ClassGroup.mk0 I.ideal = ClassGroup.mk0 L ∧
      I.a ≤ Ideal.absNorm (L : Ideal (𝓞 (K d))) ∧ 0 ≤ I.t ∧ I.t < I.a := by
  let e := ringOfIntegersEquiv d
  let J := (L : Ideal (𝓞 (K d))).comap e.toRingHom
  let n := Ideal.absNorm (L : Ideal (𝓞 (K d)))
  have hn : n ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors L
  have hJ : J.map e.toRingHom = (L : Ideal (𝓞 (K d))) :=
    Ideal.map_comap_of_surjective _ e.surjective _
  have cardJ : Nat.card (A d ⧸ J) = n :=
    Nat.card_congr (Ideal.quotientEquiv J _ e hJ.symm).toEquiv
  obtain ⟨p,hp⟩ := (parameters_bijective (U d) (V d) n hn).2 ⟨J,cardJ⟩
  have hraw : p.ideal = J := congrArg Subtype.val hp
  let I : Primitive d := ⟨p.a,p.t,p.a_pos,p.root⟩
  have scaled : (L : Ideal (𝓞 (K d))) =
      Ideal.span {e (scalar d p.c)} * (I.ideal : Ideal (𝓞 (K d))) := by
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    have left : e (⟨x,y⟩ : A d) ∈ (L : Ideal (𝓞 (K d))) ↔
        member ((p.c : ℤ)*p.a) ((p.c : ℤ)*p.t) p.c x y := by
      change (⟨x,y⟩ : A d) ∈ J ↔ _
      rw [← hraw]
      rfl
    rw [left]
    change _ ↔ ringOfIntegersEquiv d _ ∈ Ideal.span {ringOfIntegersEquiv d _} * _
    rw [scaled_mem]
    change _ ↔ (p.c : ℤ) ∣ y ∧ (p.a : ℤ)*p.c ∣ x-(p.t : ℤ)*y
    constructor
    · rintro ⟨i,j,hx,hy⟩
      exact ⟨⟨j,hy⟩,⟨i,by rw [hx,hy]; ring⟩⟩
    · rintro ⟨⟨j,hy⟩,⟨i,hx⟩⟩
      exact ⟨i,j,by rw [hy] at hx; linarith only [hx],hy⟩
  refine ⟨I,ClassGroup.mk0_eq_mk0_iff.mpr ⟨e (scalar d p.c),1,
    scalar_ne (by exact_mod_cast p.c_pos.ne'),one_ne_zero,?_⟩,?_,by positivity,?_⟩
  · simpa using scaled.symm
  · change p.a ≤ n
    exact (Nat.le_mul_of_pos_right _ (pow_pos p.c_pos 2)).trans_eq p.index_eq
  · change (p.t : ℤ) < p.a
    exact_mod_cast p.t_lt

/-- Every actual class occurs in the finite integer search 9 a² ≤ 4 |D|. -/
theorem covers_all_classes (hd : d < 0) (C : ClassGroup (𝓞 (K d))) :
    ∃ I : Primitive d, ClassGroup.mk0 I.ideal = C ∧ 0 ≤ I.t ∧ I.t < I.a ∧
      9*(I.a : ℤ)^2 ≤ 4*(4*V d-(U d)^2) := by
  obtain ⟨L,hC,hM⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  obtain ⟨I,hI,hN,ht,hta⟩ := primitive_representative L
  refine ⟨I,hI.trans hC,ht,hta,?_⟩
  let q : ℤ := 4*V d-(U d)^2
  have hq : (0:ℝ) ≤ q := by exact_mod_cast (abs_discriminant_pos hd).le
  have hdisc : (discr (K d) : ℝ) = -(q : ℝ) := by
    exact_mod_cast (show discr (K d) = -q by
      rw [QuadraticFieldDiscriminant.field_discriminant,← QuadraticCongruence.generator_discriminant]
      dsimp [q]
      ring)
  have rank : Module.finrank ℚ (K d) = 2 :=
    QuadraticAlgebra.finrank_eq_two (R := ℚ) (a := (d : ℚ)) (b := 0)
  rw [(ImaginaryQuadraticResidue.signature d hd).2,rank,hdisc,abs_neg,abs_of_nonneg hq] at hM
  norm_num at hM
  have le : (I.a : ℝ) ≤ 4 / Real.pi * (2 / 4 * Real.sqrt (q : ℝ)) :=
    (show (I.a : ℝ) ≤ Ideal.absNorm (L : Ideal (𝓞 (K d))) by exact_mod_cast hN).trans (by
      norm_num at hM ⊢
      exact hM)
  have mul : (I.a : ℝ)*Real.pi ≤ 2*Real.sqrt q := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right le Real.pi_pos.le
      _ = _ := by field_simp
  have scaled : 3*(I.a : ℝ) ≤ 2*Real.sqrt q := by
    nlinarith only [mul, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (Nat.cast_nonneg I.a : (0:ℝ) ≤ I.a)]
  have squares := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 3*I.a) scaled
  have result : 9*(I.a : ℝ)^2 ≤ 4*(q : ℝ) := by nlinarith only [squares,Real.sq_sqrt hq]
  exact_mod_cast result

private theorem primitive_span (I : Primitive d) :
    (I.ideal : Ideal (𝓞 (K d))) = Ideal.span {ringOfIntegersEquiv d (scalar d I.a)} ⊔
      Ideal.span {ringOfIntegersEquiv d (⟨I.t,1⟩ : A d)} := by
  let e := ringOfIntegersEquiv d
  let g := e (scalar d I.a)
  let h := e (⟨I.t,1⟩ : A d)
  let T : Ideal (𝓞 (K d)) := Ideal.span {g} ⊔ Ideal.span {h}
  apply le_antisymm
  · have enough : Ideal.span {1} * (I.ideal : Ideal (𝓞 (K d))) ≤ T := by
      apply (generators_test I 1 T).mpr
      simp only [one_mul]
      exact ⟨le_sup_left (α := Ideal (𝓞 (K d))) (Ideal.subset_span (Set.mem_singleton g)),
        le_sup_right (α := Ideal (𝓞 (K d))) (Ideal.subset_span (Set.mem_singleton h))⟩
    simpa using enough
  · apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr
    · exact (image_mem I _ _).mpr (by simp)
    · exact (image_mem I _ _).mpr (by simp)

private def scaledCoordinates (T : Primitive d) (n : ℤ) (w : A d) : Prop :=
  n ∣ w.im ∧ (T.a : ℤ)*n ∣ w.re-T.t*w.im

/-- Four generator products in the integral basis. All operations are on integer coordinates. -/
def productFits (I J T : Primitive d) (x y : ℤ) : Prop :=
  let z : A d := ⟨x,y⟩
  let b : ℤ := (I.a*J.a : ℕ)
  let r : A d := ⟨I.t,1⟩
  let s : A d := ⟨J.t,1⟩
  (scaledCoordinates T b (z*scalar d I.a*scalar d J.a) ∧ scaledCoordinates T b (z*scalar d I.a*s)) ∧
    (scaledCoordinates T b (z*r*scalar d J.a) ∧ scaledCoordinates T b (z*r*s))

/-- The full multiplication table of the site's class group has an integer norm test. -/
theorem class_product_iff (hd : d < 0) (I J T : Primitive d) :
    ClassGroup.mk0 I.ideal * ClassGroup.mk0 J.ideal = ClassGroup.mk0 T.ideal ↔
      ∃ x y : ℤ, normValue (U d) (V d) x y = (T.a : ℤ)*(I.a*J.a : ℕ) ∧
        productFits I J T x y := by
  let e := ringOfIntegersEquiv d
  let n := I.a*J.a
  have scalar_mul : scalar d n = scalar d I.a * scalar d J.a := by
    apply QuadraticAlgebra.ext <;> simp [scalar,n]
  have mem : e (scalar d n) ∈ ((I.ideal*J.ideal : (Ideal (𝓞 (K d)))⁰) : Ideal (𝓞 (K d))) := by
    rw [scalar_mul,map_mul]
    exact Ideal.mul_mem_mul ((image_mem I _ _).mpr (by simp)) ((image_mem J _ _).mpr (by simp))
  have nrm : Ideal.absNorm ((I.ideal*J.ideal : (Ideal (𝓞 (K d)))⁰) : Ideal (𝓞 (K d))) = n := by
    change Ideal.absNorm ((I.ideal : Ideal (𝓞 (K d)))*(J.ideal : Ideal (𝓞 (K d)))) = n
    rw [map_mul,ideal_norm,ideal_norm]
  rw [← map_mul,eq_comm,norm_and_inclusion hd T.ideal (I.ideal*J.ideal) T.a n
    T.positive (Nat.mul_pos I.positive J.positive) (ideal_norm T) nrm mem]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  let z : A d := ⟨x,y⟩
  let H := Ideal.span {e (scalar d n)} * (T.ideal : Ideal (𝓞 (K d)))
  have test (w : A d) : e w ∈ H ↔ scaledCoordinates T n w := scaled_mem T n w.re w.im
  change Ideal.span {e z} * ((I.ideal : Ideal (𝓞 (K d)))*(J.ideal : Ideal (𝓞 (K d)))) ≤ H ↔ _
  rw [← mul_assoc,primitive_span I,Ideal.mul_sup,Ideal.sup_mul,sup_le_iff]
  simp only [Ideal.span_singleton_mul_span_singleton,generators_test]
  change ((e z * e _ * e _ ∈ H ∧ e z * e _ * e _ ∈ H) ∧
    (e z * e _ * e _ ∈ H ∧ e z * e _ * e _ ∈ H)) ↔ _
  simp only [← map_mul,test]
  rfl

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
theorem product_row_bound (I J T : Primitive d) {x y : ℤ}
    (hn : normValue (U d) (V d) x y = (T.a : ℤ)*(I.a*J.a : ℕ)) :
    (4*V d-(U d)^2)*y^2 ≤ 4*(T.a : ℤ)*(I.a*J.a : ℕ) := by
  nlinarith only [square_identity (U d) (V d) x y,hn,sq_nonneg (2*x+U d*y)]

theorem fourth_power_bound {q a b c y : ℤ} (hq : 0 < q) (ha : 9*a^2 ≤ 4*q)
    (hb : 9*b^2 ≤ 4*q) (hc : 9*c^2 ≤ 4*q) (hw : q*y^2 ≤ 4*a*b*c) :
    729*y^4 ≤ 1024*q := by
  have squares := mul_self_le_mul_self (mul_nonneg hq.le (sq_nonneg y)) hw
  have ab := mul_le_mul ha hb (by positivity) (by positivity)
  have abc := mul_le_mul ab hc (by positivity) (by positivity)
  apply le_of_mul_le_mul_left (a := q^2) _ (sq_pos_of_pos hq)
  nlinarith only [mul_le_mul_of_nonneg_left squares (by decide : (0 : ℤ) ≤ 729),
    mul_le_mul_of_nonneg_left abc (by decide : (0 : ℤ) ≤ 16)]

/-- A bounded output and bounded integer witnesses always exist for a product
of bounded input ideals. The output class is the prescribed field product. -/
theorem bounded_product_exists (hd : d < 0) (I J : Primitive d)
    (hi : 9*(I.a : ℤ)^2 ≤ 4*(4*V d-(U d)^2))
    (hj : 9*(J.a : ℤ)^2 ≤ 4*(4*V d-(U d)^2)) :
    ∃ T : Primitive d, 0 ≤ T.t ∧ T.t < T.a ∧ 9*(T.a : ℤ)^2 ≤ 4*(4*V d-(U d)^2) ∧
      ClassGroup.mk0 T.ideal = ClassGroup.mk0 I.ideal * ClassGroup.mk0 J.ideal ∧
      ∃ x y : ℤ, 729*y^4 ≤ 1024*(4*V d-(U d)^2) ∧
        normValue (U d) (V d) x y = (T.a : ℤ)*(I.a*J.a : ℕ) ∧ productFits I J T x y := by
  obtain ⟨T,eq,ht,hta,small⟩ := covers_all_classes hd (ClassGroup.mk0 I.ideal * ClassGroup.mk0 J.ideal)
  obtain ⟨x,y,hn,fit⟩ := (class_product_iff hd I J T).mp eq.symm
  refine ⟨T,ht,hta,small,eq,x,y,fourth_power_bound (abs_discriminant_pos hd) hi hj small ?_,hn,fit⟩
  have h := product_row_bound I J T hn
  push_cast at h
  linarith only [h]

def Primitive.conjugate (I : Primitive d) : Primitive d where
  a := I.a
  t := -I.t-U d
  positive := I.positive
  root := by
    convert I.root using 1
    ring

def identityIdeal (d : ℤ) : Primitive d := ⟨1,0,Nat.one_pos,by simp⟩

private theorem identity_class : ClassGroup.mk0 (identityIdeal d).ideal = 1 := by
  have h : ((identityIdeal d).ideal : Ideal (𝓞 (K d))) = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (ideal_norm (identityIdeal d))
  have e : (identityIdeal d).ideal = 1 := Subtype.ext (h.trans Ideal.one_eq_top.symm)
  rw [e,map_one]

theorem conjugate_class (hd : d < 0) (I : Primitive d) :
    ClassGroup.mk0 I.conjugate.ideal = (ClassGroup.mk0 I.ideal)⁻¹ := by
  obtain ⟨k,hk⟩ := I.root
  have hfit : productFits I I.conjugate (identityIdeal d) I.a 0 := by
    let a : ℤ := I.a
    let t := I.t
    let u := U d
    let v := V d
    have root : t^2+u*t+v=a*k := hk
    have eqv : productFits I I.conjugate (identityIdeal d) I.a 0 ↔
        (((a*a ∣ 0) ∧ (a*a ∣ a*a*a)) ∧ ((a*a ∣ a*a) ∧ (a*a ∣ a*a*(-t-u)))) ∧
        (((a*a ∣ a*a) ∧ (a*a ∣ a*a*t)) ∧ ((a*a ∣ 0) ∧ (a*a ∣ -a*(t^2+u*t+v)))) := by
      dsimp [productFits,scaledCoordinates,scalar,identityIdeal,Primitive.conjugate,a,t,u,v]
      ring_nf
    apply eqv.mpr
    exact ⟨⟨⟨dvd_zero _,dvd_mul_right _ _⟩,⟨dvd_rfl,dvd_mul_right _ _⟩⟩,
      ⟨⟨dvd_rfl,dvd_mul_right _ _⟩,⟨dvd_zero _,⟨-k,by rw [root]; ring⟩⟩⟩⟩
  have product := (class_product_iff hd I I.conjugate (identityIdeal d)).mpr
    ⟨I.a,0,by simp [normValue,identityIdeal,Primitive.conjugate,pow_two],hfit⟩
  rw [identity_class] at product
  apply eq_inv_iff_mul_eq_one.mpr
  rw [mul_comm]
  exact product

/-- Cubic torsion in the actual class group has a single bounded norm witness. -/
theorem cube_eq_one_iff (hd : d < 0) (I : Primitive d) :
    (ClassGroup.mk0 I.ideal)^3 = 1 ↔
      ∃ x y : ℤ, normValue (U d) (V d) x y = (I.a : ℤ)^3 ∧
        productFits I I I.conjugate x y := by
  have test := class_product_iff hd I I I.conjugate
  rw [conjugate_class hd] at test
  have one : (ClassGroup.mk0 I.ideal)^3 = 1 ↔
      ClassGroup.mk0 I.ideal * ClassGroup.mk0 I.ideal = (ClassGroup.mk0 I.ideal)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,pow_succ,pow_two]
  rw [one,test]
  simp only [Primitive.conjugate,Nat.cast_mul]
  ring_nf

theorem bounded_cube_eq_one_iff (hd : d < 0) (I : Primitive d)
    (small : 9*(I.a : ℤ)^2 ≤ 4*(4*V d-(U d)^2)) :
    (ClassGroup.mk0 I.ideal)^3 = 1 ↔
      ∃ x y : ℤ, 729*y^4 ≤ 1024*(4*V d-(U d)^2) ∧
        normValue (U d) (V d) x y = (I.a : ℤ)^3 ∧ productFits I I I.conjugate x y := by
  rw [cube_eq_one_iff hd]
  constructor
  · rintro ⟨x,y,h,fit⟩
    refine ⟨x,y,fourth_power_bound (abs_discriminant_pos hd) small small small ?_,h,fit⟩
    nlinarith only [square_identity (U d) (V d) x y,h,sq_nonneg (2*x+U d*y)]
  · rintro ⟨x,y,_,h,fit⟩
    exact ⟨x,y,h,fit⟩


/-- Test a power of a two-generator ideal on its mixed products. -/
theorem two_generator_power {R : Type*} [CommRing R] (g h : R) (L H : Ideal R)
    (basis : L = Ideal.span {g} ⊔ Ideal.span {h}) (n : ℕ) (z : R) :
    Ideal.span {z} * L^n ≤ H ↔
      ∀ k ≤ n, z*g^(n-k)*h^k ∈ H := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have step : Ideal.span {z} * L^(n+1) =
        Ideal.span {z*g} * L^n ⊔ Ideal.span {z*h} * L^n := by
      conv_lhs => rw [pow_succ',← mul_assoc]
      have basic : Ideal.span {z} * L = Ideal.span {z*g} ⊔ Ideal.span {z*h} := by
        rw [basis,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]
      rw [basic,Ideal.sup_mul]
    rw [step,sup_le_iff,ih,ih]
    constructor
    · rintro ⟨left,right⟩ k hk
      cases k with
      | zero => simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using left 0 (Nat.zero_le n)
      | succ k =>
        have hk' : k ≤ n := by omega
        simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using right k hk'
    · intro hmem
      constructor
      · intro k hk
        have q := hmem k (by omega)
        rw [show n+1-k = (n-k)+1 by omega,pow_succ] at q
        simpa [mul_assoc,mul_comm,mul_left_comm] using q
      · intro k hk
        have q := hmem (k+1) (by omega)
        simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using q

omit [Fact (Squarefree d)] [Fact (d ≠ 1)] in
private theorem scalar_power (a : ℤ) (n : ℕ) :
    (scalar d a)^n = scalar d (a^n) := by
  induction n with
  | zero => apply QuadraticAlgebra.ext <;> simp [scalar] <;> rfl
  | succ n ih =>
    rw [pow_succ,ih]
    apply QuadraticAlgebra.ext <;> simp [scalar,pow_succ]

private theorem scalar_member (n : ℕ) (w : A d) :
    ringOfIntegersEquiv d w ∈ Ideal.span {ringOfIntegersEquiv d (scalar d n)} ↔
      (n : ℤ) ∣ w.re ∧ (n : ℤ) ∣ w.im := by
  have ht : ((identityIdeal d).ideal : Ideal (𝓞 (K d))) = ⊤ :=
    Ideal.absNorm_eq_one_iff.mp (ideal_norm (identityIdeal d))
  have q := scaled_mem (identityIdeal d) n w.re w.im
  rw [ht,← Ideal.one_eq_top,mul_one] at q
  simpa [identityIdeal,and_comm] using q

private theorem cancel_power_factor {a w : ℤ} (ha : a ≠ 0) {k n : ℕ} (hk : k ≤ n) :
    a^n ∣ a^(n-k)*w ↔ a^k ∣ w := by
  have powers : a^n = a^(n-k)*a^k := by rw [← pow_add,Nat.sub_add_cancel hk]
  rw [powers]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,mul_left_cancel₀ (pow_ne_zero (n-k) ha) (by simpa only [mul_assoc] using hc)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,by ring⟩

/-- Integer divisibilities for powers of a single primitive ideal. -/
def powerFits (I : Primitive d) (n : ℕ) (x y : ℤ) : Prop :=
  ∀ k ≤ n,
    let w : A d := (⟨x,y⟩ : A d)*(⟨I.t,1⟩ : A d)^k
    (I.a : ℤ)^k ∣ w.re ∧ (I.a : ℤ)^k ∣ w.im

/-- A single norm equation detects every torsion layer of the actual field class group. -/
theorem pow_eq_one_iff (hd : d < 0) (I : Primitive d) (n : ℕ) :
    (ClassGroup.mk0 I.ideal)^n = 1 ↔
      ∃ x y : ℤ, normValue (U d) (V d) x y = (I.a : ℤ)^n ∧ powerFits I n x y := by
  let e := ringOfIntegersEquiv d
  let g := scalar d I.a
  let h : A d := ⟨I.t,1⟩
  let L : Ideal (𝓞 (K d)) := I.ideal
  let H : Ideal (𝓞 (K d)) := Ideal.span {e (scalar d (I.a^n : ℕ))}
  have fieldPower : e (scalar d (I.a^n : ℕ)) = (e g)^n := by
    rw [← map_pow]
    simp [g,scalar_power]
  have mem : e (scalar d (I.a^n : ℕ)) ∈ L^n := by
    rw [fieldPower]
    exact Ideal.pow_mem_pow ((image_mem I I.a 0).mpr (by simp)) n
  have nrm : Ideal.absNorm ((I.ideal^n : (Ideal (𝓞 (K d)))⁰) : Ideal (𝓞 (K d))) = I.a^n := by
    change Ideal.absNorm ((I.ideal : Ideal (𝓞 (K d)))^n) = _
    rw [map_pow,ideal_norm]
  have eq := norm_and_inclusion hd 1 (I.ideal^n) 1 (I.a^n) Nat.one_pos (pow_pos I.positive n)
    (by simp) nrm mem
  rw [eq_comm,← map_pow]
  convert eq using 1
  · simp
  simp only [Nat.cast_one,one_mul,Nat.cast_pow,OneMemClass.coe_one,mul_one]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  let z : A d := ⟨x,y⟩
  change powerFits I n x y ↔ Ideal.span {e z} * L^n ≤ H
  rw [two_generator_power (e g) (e h) L H (primitive_span I)]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have form : e z*(e g)^(n-k)*(e h)^k =
      e (scalar d ((I.a : ℤ)^(n-k)) * (z*h^k)) := by
    rw [← map_pow,← map_pow,← map_mul,← map_mul,show g^(n-k) = scalar d ((I.a : ℤ)^(n-k)) from scalar_power _ _]
    congr 1
    ac_rfl
  rw [form]
  change _ ↔ _ ∈ Ideal.span {e (scalar d (I.a^n : ℕ))}
  rw [scalar_member]
  simp only [scalar,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,mul_zero,zero_mul,
    add_zero,Nat.cast_pow]
  rw [cancel_power_factor (by exact_mod_cast I.positive.ne') hk,
    cancel_power_factor (by exact_mod_cast I.positive.ne') hk]

theorem bounded_pow_eq_one_iff (hd : d < 0) (I : Primitive d) (n : ℕ) :
    (ClassGroup.mk0 I.ideal)^n = 1 ↔ ∃ x y : ℤ,
      (4*V d-(U d)^2)*y^2 ≤ 4*(I.a : ℤ)^n ∧
      normValue (U d) (V d) x y = (I.a : ℤ)^n ∧ powerFits I n x y := by
  rw [pow_eq_one_iff hd]
  constructor
  · rintro ⟨x,y,hn,hf⟩
    exact ⟨x,y,by nlinarith only [square_identity (U d) (V d) x y,hn,sq_nonneg (2*x+U d*y)],hn,hf⟩
  · rintro ⟨x,y,_,hn,hf⟩
    exact ⟨x,y,hn,hf⟩


/-- Bounded representatives passing the integer norm test at exponent n. -/
def PowerCandidate (d : ℤ) (n : ℕ) :=
  {I : Primitive d // 0 ≤ I.t ∧ I.t < I.a ∧
    9*(I.a : ℤ)^2 ≤ 4*(4*V d-(U d)^2) ∧
    ∃ x y : ℤ, (4*V d-(U d)^2)*y^2 ≤ 4*(I.a : ℤ)^n ∧
      normValue (U d) (V d) x y = (I.a : ℤ)^n ∧ powerFits I n x y}

def sameCandidate {n : ℕ} (I J : PowerCandidate d n) : Prop :=
  ∃ x y : ℤ, (y = -1 ∨ y = 0 ∨ y = 1) ∧
    (2*x+U d*y)^2 = 4*(I.val.a : ℤ)*J.val.a-(4*V d-(U d)^2)*y^2 ∧
    fits (U d) (V d) I.val.a I.val.t J.val.a J.val.t x y

private theorem sameCandidate_iff (hd : d < 0) {n : ℕ} (I J : PowerCandidate d n) :
    sameCandidate I J ↔ ClassGroup.mk0 I.val.ideal = ClassGroup.mk0 J.val.ideal := by
  have hI := I.property.2.2.1
  have hJ := J.property.2.2.1
  apply (class_eq_iff_three_rows hd I.val J.val ?_).symm
  nlinarith only [hI,hJ,sq_nonneg ((I.val.a : ℤ)-(J.val.a : ℤ)),abs_discriminant_pos hd]

def candidateSetoid (hd : d < 0) (n : ℕ) : Setoid (PowerCandidate d n) where
  r := sameCandidate
  iseqv := ⟨fun I => (sameCandidate_iff hd I I).mpr rfl,
    fun {I J} h => (sameCandidate_iff hd J I).mpr ((sameCandidate_iff hd I J).mp h).symm,
    fun {I J K} h k => (sameCandidate_iff hd I K).mpr
      (((sameCandidate_iff hd I J).mp h).trans ((sameCandidate_iff hd J K).mp k))⟩

/-- Count each equivalence class of successful bounded integer pairs once. -/
noncomputable def arithmeticPowerCount (hd : d < 0) (n : ℕ) : ℕ :=
  Nat.card (Quotient (candidateSetoid hd n))

/-- The count defined from integers equals the torsion count in the actual field. -/
theorem arithmetic_power_count_eq (hd : d < 0) (n : ℕ) :
    arithmeticPowerCount hd n =
      Nat.card (powMonoidHom n : ClassGroup (𝓞 (K d)) →* ClassGroup (𝓞 (K d))).ker := by
  let A := ClassGroup (𝓞 (K d))
  let L := (powMonoidHom n : A →* A).ker
  let f (I : PowerCandidate d n) : L :=
    ⟨ClassGroup.mk0 I.val.ideal, (bounded_pow_eq_one_iff hd I.val n).mpr I.property.2.2.2⟩
  let F : Quotient (candidateSetoid hd n) → L := Quotient.lift f
    (fun I J h => Subtype.ext ((sameCandidate_iff hd I J).mp h))
  have inj : Function.Injective F := by
    intro X Y
    induction X using Quotient.inductionOn with
    | _ I =>
      induction Y using Quotient.inductionOn with
      | _ J =>
        intro h
        apply Quotient.sound
        exact (sameCandidate_iff hd I J).mpr (congrArg Subtype.val h)
  have onto : Function.Surjective F := by
    rintro ⟨C,h⟩
    obtain ⟨I,he,ht,hta,hsmall⟩ := covers_all_classes hd C
    have killed : (ClassGroup.mk0 I.ideal)^n = 1 := by rw [he]; exact h
    let w : PowerCandidate d n := ⟨I,ht,hta,hsmall,(bounded_pow_eq_one_iff hd I n).mp killed⟩
    exact ⟨Quotient.mk _ w,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective F ⟨inj,onto⟩)

end CohenLenstraWork.SmallIdealClassEquality
