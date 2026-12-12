module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.ShortSlopeLists

variable {F : Type*} [Field F]

theorem distinct (a : F) (ha : a ≠ 0) : Function.Injective (fun n : F => 1+n*a) :=
  fun _ _ h => mul_right_cancel₀ ha (add_left_cancel h)

theorem actual_only (a n : F) (ha : a ≠ 0) : 1+n*a = 1 ↔ n = 0 := by
  simp [ha]

theorem skip_zero (a n : F) (ha : a ≠ 0) : 1+n*a = 0 ↔ n = -1/a := by
  rw [eq_div_iff ha, add_comm, ← eq_neg_iff_add_eq_zero]

theorem sum_over_steps [Fintype F] {A : Type*} [AddCommMonoid A]
    (f : F → A) (n : F) (hn : n ≠ 0) :
    (∑ a : F, f (1+n*a)) = ∑ j : F, f j :=
  Equiv.sum_comp ((Equiv.mulLeft₀ n hn).trans (Equiv.addLeft 1)) f

theorem sum_nonzero_steps [Fintype F] [DecidableEq F] {A : Type*} [AddCommGroup A]
    (f : F → A) (n : F) (hn : n ≠ 0) :
    (∑ a ∈ Finset.univ.erase (0 : F), f (1+n*a)) = (∑ j : F, f j) - f 1 := by
  simp [Finset.sum_erase_eq_sub, sum_over_steps f n hn]

theorem two_roots {x y z u v : F}
    (hu : y*u^2+x*u+z = 0) (hv : y*v^2+x*v+z = 0) (huv : u ≠ v) :
    x+y*(u+v) = 0 :=
  (mul_eq_zero.mp (show (u-v)*(x+y*(u+v)) = 0 by
    linear_combination hu-hv)).resolve_left (sub_ne_zero.mpr huv)

theorem three_roots {x y z u v w : F}
    (hu : y*u^2+x*u+z = 0) (hv : y*v^2+x*v+z = 0) (hw : y*w^2+x*w+z = 0)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  let ha := two_roots hu hv huv
  let hb := two_roots hu hw huw
  let hy := (mul_eq_zero.mp (show y*(v-w) = 0 by
    linear_combination ha-hb)).resolve_right (sub_ne_zero.mpr hvw)
  let hx : x = 0 := by simpa [hy] using ha
  ⟨hx, hy, by simpa [hx, hy] using hu⟩

theorem normal_on_row {x y z a b c l k : F}
    (hu : x+l*y+k*z = 0) (hv : a+l*b+k*c = 0) :
    (z*a-x*c)*(x*b-y*a) = l*k*(y*c-z*b)^2 := by
  linear_combination (b*l*(y*c-z*b)-c*(x*b-y*a))*hu +
    (z*(x*b-y*a)-y*l*(y*c-z*b))*hv

end Syxtek.CohenLenstra.ShortSlopeLists

#print axioms Syxtek.CohenLenstra.ShortSlopeLists.distinct
#print axioms Syxtek.CohenLenstra.ShortSlopeLists.actual_only
#print axioms Syxtek.CohenLenstra.ShortSlopeLists.skip_zero
#print axioms Syxtek.CohenLenstra.ShortSlopeLists.sum_over_steps
#print axioms Syxtek.CohenLenstra.ShortSlopeLists.sum_nonzero_steps
#print axioms Syxtek.CohenLenstra.ShortSlopeLists.two_roots
#print axioms Syxtek.CohenLenstra.ShortSlopeLists.three_roots
#print axioms Syxtek.CohenLenstra.ShortSlopeLists.normal_on_row
