import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Tactic

/-!
# Quadratic ideals in triangular lattice coordinates

Use the basis 1, ω with ω² = uω - v. The two lattice generators have
coordinates (r,0) and (b,c). Multiplication by ω sends (x,y) to
(-vy,x+uy).
-/

namespace CohenLenstraWork.QuadraticIdealLattice

def member (r b c x y : ℤ) : Prop :=
  ∃ i j : ℤ, x = r*i + b*j ∧ y = c*j

def stable (u v r b c : ℤ) : Prop :=
  ∀ x y, member r b c x y → member r b c (-v*y) (x+u*y)

/-- Stability of a full-rank triangular lattice under ω is exactly a
single quadratic congruence after removing the common factor c. -/
theorem stable_iff (u v r b c : ℤ) (hr : r ≠ 0) (hc : c ≠ 0) :
    stable u v r b c ↔
      ∃ a t : ℤ, r = c*a ∧ b = c*t ∧ a ∣ t^2 + u*t + v := by
  constructor
  · intro closed
    have first : member r b c r 0 := ⟨1, 0, by ring, by ring⟩
    have second : member r b c b c := ⟨0, 1, by ring, by ring⟩
    obtain ⟨i, a, hx, hy⟩ := closed r 0 first
    have r_eq : r = c*a := by simpa using hy
    have a_ne : a ≠ 0 := by intro h; apply hr; simp [r_eq,h]
    have z : a * (c*i+b) = 0 := by
      calc
        _ = r*i+b*a := by rw [r_eq]; ring
        _ = 0 := by simpa using hx.symm
    have bi := (mul_eq_zero.mp z).resolve_left a_ne
    let t := -i
    have b_eq : b = c*t := by dsimp [t]; linarith
    obtain ⟨j, s, sx, sy⟩ := closed b c second
    have s_eq : s = t+u := by
      apply mul_left_cancel₀ hc
      rw [← sy, b_eq]
      ring
    refine ⟨a,t,r_eq,b_eq,-j,?_⟩
    have identity : c*(-v) = c*(a*j+t*(t+u)) := by
      calc
        _ = -v*c := by ring
        _ = r*j+b*s := sx
        _ = _ := by rw [r_eq,b_eq,s_eq]; ring
    have reduced := mul_left_cancel₀ hc identity
    linarith only [show -v = a*j+t*(t+u) from reduced]
  · rintro ⟨a,t,rfl,rfl,k,hk⟩ x y ⟨i,j,rfl,rfl⟩
    refine ⟨-t*i-k*j, a*i+(t+u)*j, ?_, by ring⟩
    calc
      _ = c*(-v*j) := by ring
      _ = c*((-(a*k)+t^2+u*t)*j) := by rw [← hk]; ring
      _ = _ := by ring

/-- A stable lattice gives an ideal of the integral quadratic order. -/
def asIdeal (u v r b c : ℤ) (closed : stable u v r b c) :
    Ideal (QuadraticAlgebra ℤ (-v) u) where
  carrier := {z | member r b c z.re z.im}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    intro z w hz hw
    obtain ⟨i,j,hx,hy⟩ := hz
    obtain ⟨k,l,wx,wy⟩ := hw
    refine ⟨i+k,j+l,?_,?_⟩
    · change z.re+w.re = _
      rw [hx,wx]
      ring
    · change z.im+w.im = _
      rw [hy,wy]
      ring
  smul_mem' := by
    intro z w hw
    obtain ⟨k,l,ox,oy⟩ := closed w.re w.im hw
    obtain ⟨i,j,hx,hy⟩ := hw
    refine ⟨z.re*i+z.im*k,z.re*j+z.im*l,?_,?_⟩
    · change z.re*w.re+(-v)*z.im*w.im = _
      linear_combination z.re*hx + z.im*ox
    · change z.re*w.im+z.im*w.re+u*z.im*w.im = _
      linear_combination z.re*hy + z.im*oy

/-- The congruence characterizes genuine ideals with the stated lattice. -/
theorem ideal_iff (u v r b c : ℤ) (hr : r ≠ 0) (hc : c ≠ 0) :
    (∃ I : Ideal (QuadraticAlgebra ℤ (-v) u),
      ∀ z, z ∈ I ↔ member r b c z.re z.im) ↔
      ∃ a t : ℤ, r = c*a ∧ b = c*t ∧ a ∣ t^2 + u*t + v := by
  rw [← stable_iff u v r b c hr hc]
  constructor
  · rintro ⟨I,hi⟩ x y hxy
    let w : QuadraticAlgebra ℤ (-v) u := ⟨x,y⟩
    have hw : w ∈ I := (hi w).mpr hxy
    have prod := (hi _).mp (I.mul_mem_left QuadraticAlgebra.omega hw)
    simpa only [w, QuadraticAlgebra.omega_mul_mk] using prod
  · exact fun h ↦ ⟨asIdeal u v r b c h, fun _ ↦ Iff.rfl⟩

end CohenLenstraWork.QuadraticIdealLattice
