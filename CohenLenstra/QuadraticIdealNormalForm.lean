import QuadraticIdealIndex
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib

/-!
# Normal forms for finite-index ideals of integral quadratic orders

The horizontal intersection and the vertical projection are integer ideals.
Their positive generators give the two diagonal entries of the normal form.
-/

namespace CohenLenstraWork.QuadraticIdealLattice

abbrev Order (u v : ℤ) := QuadraticAlgebra ℤ (-v) u

variable {u v : ℤ}

private theorem scale_mem (I : Ideal (Order u v)) (k : ℤ) {x y : ℤ}
    (h : (⟨x,y⟩ : Order u v) ∈ I) : (⟨k*x,k*y⟩ : Order u v) ∈ I := by
  simpa [QuadraticAlgebra.mk_mul_mk] using I.mul_mem_left (⟨k,0⟩ : Order u v) h

private def horizontal (I : Ideal (Order u v)) : Ideal ℤ where
  carrier := {x | (⟨x,0⟩ : Order u v) ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := by
    intro x y hx hy
    have h := I.add_mem hx hy
    change (⟨x+y,0+0⟩ : Order u v) ∈ I at h
    change (⟨x+y,0⟩ : Order u v) ∈ I
    simpa only [add_zero] using h
  smul_mem' := by intro k x hx; simpa using scale_mem I k hx

private def vertical (I : Ideal (Order u v)) : Ideal ℤ where
  carrier := {y | ∃ x : ℤ, (⟨x,y⟩ : Order u v) ∈ I}
  zero_mem' := ⟨0,I.zero_mem⟩
  add_mem' := by
    rintro y z ⟨x,hx⟩ ⟨w,hw⟩
    exact ⟨x+w,I.add_mem hx hw⟩
  smul_mem' := by rintro k y ⟨x,hx⟩; exact ⟨k*x,scale_mem I k hx⟩

private theorem generator (J : Ideal ℤ) (x : ℤ) :
    x ∈ J ↔ (Ideal.absNorm J : ℤ) ∣ x := by
  conv_lhs => rw [← Int.ideal_span_absNorm_eq_self J]
  exact Ideal.mem_span_singleton

def Normal (I : Ideal (Order u v)) (r c : ℕ) (b : ℤ) : Prop :=
  0 < r ∧ 0 < c ∧ 0 ≤ b ∧ b < r ∧ ∀ z, z ∈ I ↔ member r b c z.re z.im

private theorem exists_normal_of_integer (I : Ideal (Order u v)) (k : ℤ) (hk : k ≠ 0)
    (hI : (⟨k,0⟩ : Order u v) ∈ I) : ∃ r c b, Normal I r c b := by
  let r := Ideal.absNorm (horizontal I)
  let c := Ideal.absNorm (vertical I)
  have horizontal_iff (x : ℤ) : (⟨x,0⟩ : Order u v) ∈ I ↔ (r : ℤ) ∣ x :=
    generator (horizontal I) x
  have vertical_iff (y : ℤ) :
      (∃ x : ℤ, (⟨x,y⟩ : Order u v) ∈ I) ↔ (c : ℤ) ∣ y := generator (vertical I) y
  have hvk : (⟨0,k⟩ : Order u v) ∈ I := by
    simpa only [QuadraticAlgebra.omega_mul_mk, mul_zero, add_zero] using
      I.mul_mem_left QuadraticAlgebra.omega hI
  have pos_of_dvd (m : ℕ) (hm : (m : ℤ) ∣ k) : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    simp [hm0,hk] at hm
  have hr := pos_of_dvd r ((horizontal_iff k).mp hI)
  have hc := pos_of_dvd c ((vertical_iff k).mp ⟨0,hvk⟩)
  have hR : (⟨(r : ℤ),0⟩ : Order u v) ∈ I := (horizontal_iff _).mpr dvd_rfl
  obtain ⟨w,hw⟩ := (vertical_iff (c : ℤ)).mpr dvd_rfl
  let b := w%(r : ℤ)
  have rp : (0 : ℤ) < r := by exact_mod_cast hr
  have hb : (⟨b,(c : ℤ)⟩ : Order u v) ∈ I := by
    have hsub := I.sub_mem hw (scale_mem I (w/(r : ℤ)) hR)
    have mod_eq : w-(w/(r : ℤ))*(r : ℤ) = b := by
      dsimp [b]
      linarith only [Int.emod_add_mul_ediv w (r : ℤ)]
    simpa only [QuadraticAlgebra.mk_sub_mk, mul_zero, sub_zero, mod_eq] using hsub
  refine ⟨r,c,b,hr,hc,Int.emod_nonneg _ rp.ne',Int.emod_lt_of_pos _ rp,?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := (vertical_iff y).mp ⟨x,hz⟩
    have hh : (⟨x-j*b,0⟩ : Order u v) ∈ I := by
      have hsub := I.sub_mem hz (scale_mem I j hb)
      simpa only [QuadraticAlgebra.mk_sub_mk, hj, mul_comm j (c : ℤ), sub_self] using hsub
    obtain ⟨i,hi⟩ := (horizontal_iff _).mp hh
    exact ⟨i,j,by dsimp; linarith only [hi],hj⟩
  · rintro ⟨i,j,hx,hy⟩
    have hsum := I.add_mem (scale_mem I i hR) (scale_mem I j hb)
    change (⟨i*(r : ℤ)+j*b,i*0+j*(c : ℤ)⟩ : Order u v) ∈ I at hsum
    change x = _ at hx
    change y = _ at hy
    simpa only [mul_zero, zero_add, mul_comm i (r : ℤ),
      mul_comm j b, mul_comm j (c : ℤ), ← hx, ← hy] using hsum

/-- Every ideal with positive quotient cardinality has a reduced triangular basis. -/
theorem exists_normal (I : Ideal (Order u v)) (hq : Nat.card (Order u v ⧸ I) ≠ 0) :
    ∃ r c b, Normal I r c b := by
  let _ : Finite (Order u v ⧸ I) := Nat.finite_of_card_ne_zero hq
  let _ := Fintype.ofFinite (Order u v ⧸ I)
  let n := Nat.card (Order u v ⧸ I)
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast hq
  apply exists_normal_of_integer I (n : ℤ) hn
  have hcast : (n : Order u v) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_natCast]
    simpa only [n,Nat.card_eq_fintype_card] using Nat.cast_card_eq_zero (Order u v ⧸ I))
  exact hcast

private theorem axis_iff (r b c x : ℤ) (hc : c ≠ 0) :
    member r b c x 0 ↔ r ∣ x := by
  constructor
  · rintro ⟨i,j,xx,yy⟩
    have j0 := (mul_eq_zero.mp yy.symm).resolve_left hc
    exact ⟨i,by simpa [j0] using xx⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,0,by simpa using hi,by simp⟩

private theorem projection_iff (r b c y : ℤ) : (∃ x, member r b c x y) ↔ c ∣ y := by
  constructor
  · rintro ⟨x,i,j,_,hy⟩
    exact ⟨j,hy⟩
  · rintro ⟨j,hy⟩
    exact ⟨b*j,0,j,by ring,hy⟩

/-- The two positive diagonals and the reduced shear are uniquely determined
by the ideal. -/
theorem normal_unique {I : Ideal (Order u v)} {r c r' c' : ℕ} {b b' : ℤ}
    (h : Normal I r c b) (h' : Normal I r' c' b') : r = r' ∧ c = c' ∧ b = b' := by
  obtain ⟨hr,hc,hb,hbr,rep⟩ := h
  obtain ⟨hr',hc',hb',hbr',rep'⟩ := h'
  have same (x y : ℤ) : member r b c x y ↔ member r' b' c' x y :=
    (rep ⟨x,y⟩).symm.trans (rep' ⟨x,y⟩)
  have slices (x : ℤ) : (r : ℤ) ∣ x ↔ (r' : ℤ) ∣ x :=
    (axis_iff r b c x (by exact_mod_cast hc.ne')).symm.trans <|
      (same x 0).trans (axis_iff r' b' c' x (by exact_mod_cast hc'.ne'))
  have projections (y : ℤ) : (c : ℤ) ∣ y ↔ (c' : ℤ) ∣ y :=
    (projection_iff r b c y).symm.trans <|
      (exists_congr fun x ↦ same x y).trans (projection_iff r' b' c' y)
  have re : r = r' := by
    exact_mod_cast Int.dvd_antisymm (Int.natCast_nonneg r) (Int.natCast_nonneg r')
      ((slices _).mpr dvd_rfl) ((slices _).mp dvd_rfl)
  have ce : c = c' := by
    exact_mod_cast Int.dvd_antisymm (Int.natCast_nonneg c) (Int.natCast_nonneg c')
      ((projections _).mpr dvd_rfl) ((projections _).mp dvd_rfl)
  subst r'
  subst c'
  obtain ⟨i,j,hx,hy⟩ := (same b (c : ℤ)).mp ⟨0,1,by ring,by ring⟩
  have jne : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have j1 : j = 1 := mul_left_cancel₀ jne (by simpa using hy.symm)
  rw [j1,mul_one] at hx
  have mod_eq : b' % (r : ℤ) = b % (r : ℤ) := Int.modEq_iff_dvd.mpr
    (show (r : ℤ) ∣ b-b' from ⟨i,by linarith only [hx]⟩)
  exact ⟨rfl,rfl,by simpa only [Int.emod_eq_of_lt hb hbr,Int.emod_eq_of_lt hb' hbr']
    using mod_eq.symm⟩

theorem normal_card {I : Ideal (Order u v)} {r c : ℕ} {b : ℤ} (h : Normal I r c b) :
    Nat.card (Order u v ⧸ I) = r*c := by
  obtain ⟨hr,hc,_,_,rep⟩ := h
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have closed := (stable_iff u v r b c hr0 hc0).mpr
    ((ideal_iff u v r b c hr0 hc0).mp ⟨I,rep⟩)
  have eqI : I = asIdeal u v r b c closed := SetLike.ext rep
  rw [eqI]
  exact quotient_card u v b r c hr hc closed

end CohenLenstraWork.QuadraticIdealLattice
