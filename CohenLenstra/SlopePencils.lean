module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.SlopePencils

variable {F : Type*} [Field F]

theorem plane_phase (X Y Z u v a b t : F) :
    (-(u*a+v*b)*t)*X+(a*t)*Y+(b*t)*Z =
      t*(a*(Y-u*X)+b*(Z-v*X)) := by ring

theorem misses_line (X Y Z u v a b j : F)
    (hj : j ≠ 0) (he : a*(Y-u*X)+b*(Z-v*X)=j) :
    ¬ (Y=u*X ∧ Z=v*X) := by
  rintro ⟨rfl, rfl⟩
  exact hj (by simpa using he.symm)

theorem nonzero_plane [DecidableEq F] [Fintype F] {R : Type*} [CommRing R]
    (T E : F → R) (h k : F) :
    (∑ j ∈ Finset.univ.erase (0 : F), T j * (E (h*j)-E (k*j))) =
    (∑ j : F, T j * E (h*j)) - ∑ j : F, T j * E (k*j) := by
  rw [← Finset.sum_sub_distrib]
  simpa only [mul_sub, mul_zero, sub_self, add_zero] using
    (Finset.sum_erase_add (s := Finset.univ) (fun j => T j * (E (h*j)-E (k*j)))
      (Finset.mem_univ (0 : F)))

theorem unchanged_content (x y z r s k : ℤ) (hy : k ∣ y) (hz : k ∣ z) :
    k ∣ x+r*y+s*z ↔ k ∣ x := by
  rw [dvd_add_left (dvd_mul_of_dvd_right hz s), dvd_add_left (dvd_mul_of_dvd_right hy r)]

theorem ternary_filter (j : ℕ) :
    (3:ℤ)^j - 2 * (∑ i ∈ Finset.range j, (3:ℤ)^i) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Finset.sum_range_succ]
    linear_combination ih

theorem filter_rectangle (i j : ℕ) :
    (∑ r ∈ Finset.range (i+1), ∑ s ∈ Finset.range (j+1),
      if r=i then (if s=j then (3:ℤ)^s else -2*3^s) else 0) = 1 := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_self i))]
  · rw [Finset.sum_range_succ]
    simp only [if_true]
    rw [Finset.sum_congr rfl
      (show ∀ x ∈ Finset.range j, (if x=j then (3:ℤ)^x else -2*3^x) = -2*3^x
        from fun _ hx => if_neg (Nat.ne_of_lt (Finset.mem_range.mp hx))), ← Finset.mul_sum]
    linear_combination ternary_filter j
  · exact fun b _ hb => by simp [hb]

theorem collect_modes {I : Type*} [Fintype I] {R : Type*} [CommRing R]
    (m : I → I → R) (c f : I → R)
    (hc : ∀ t, ∑ s : I, c s * m s t = 1) :
    (∑ s : I, c s * ∑ t : I, m s t * f t) = ∑ t : I, f t := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun t _ => by rw [← Finset.sum_mul, hc t, one_mul])

theorem phase_scale (kd c u v x y z : F) (hc : kd*c=1) :
    kd*(c*(x+u*y+v*z)) = x+u*y+v*z := by
  rw [← mul_assoc, hc, one_mul]

end Syxtek.CohenLenstra.SlopePencils

#print axioms Syxtek.CohenLenstra.SlopePencils.plane_phase
#print axioms Syxtek.CohenLenstra.SlopePencils.misses_line
#print axioms Syxtek.CohenLenstra.SlopePencils.nonzero_plane
#print axioms Syxtek.CohenLenstra.SlopePencils.unchanged_content
#print axioms Syxtek.CohenLenstra.SlopePencils.ternary_filter
#print axioms Syxtek.CohenLenstra.SlopePencils.filter_rectangle
#print axioms Syxtek.CohenLenstra.SlopePencils.collect_modes
#print axioms Syxtek.CohenLenstra.SlopePencils.phase_scale
