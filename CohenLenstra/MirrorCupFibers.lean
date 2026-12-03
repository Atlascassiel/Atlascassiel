import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic

namespace Syxtek.CohenLenstra.MirrorCupFibers

/-- At a place over three the first possibly unramified unit layer is s cubed. -/
theorem kummer_cube_layer {R : Type*} [CommRing R] (s x : R) (hs : s^2+3=0) :
    (1+s*x)^3=1+s^3*(x^3-x-s*x^2) := by
  linear_combination (s*x+s^2*x^2)*hs

/-- The four projective normals over the field with three elements. -/
theorem four_normals (x y : ZMod 3) (h : (x,y) ≠ (0,0)) :
    ∃ c : ZMod 3, c ≠ 0 ∧
      ((x,y)=(c,0) ∨ (x,y)=(0,c) ∨ (x,y)=(c,c) ∨ (x,y)=(c,-c)) := by
  revert x y
  decide

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

theorem opposite_eigen_zero (t : V →ₗ[ZMod 3] V) (v : V)
    (hp : t v = v) (hm : t v = -v) : v = 0 := by
  have hv : v = -v := hp.symm.trans hm
  have hzero : (2 : ZMod 3) • v = 0 := by
    rw [two_smul]
    exact (congrArg (fun x => v+x) hv).trans (add_neg_cancel v)
  exact (smul_eq_zero.mp hzero).resolve_left (by decide)

/-- The reflection-fixed space maps onto the rotation invariants in the rotation image. -/
theorem fixed_maps_to_kernel_range (t n : V →ₗ[ZMod 3] V)
    (invol : ∀ w, t (t w) = w) (anti : ∀ w, t (n w) = -n (t w))
    (nil : ∀ w, n (n (n w)) = 0) (kerneg : ∀ w, n w = 0 → t w = -w) (v : V) :
    (∃ w, t w = w ∧ n w = v) ↔ n v = 0 ∧ ∃ w, n w = v := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨opposite_eigen_zero t (n (n w)) ?_ (kerneg _ (nil w)),w,rfl⟩
    rw [anti,anti,hw,map_neg,neg_neg]
  · rintro ⟨hv,w,hw⟩
    have h := anti w
    rw [hw,kerneg v hv] at h
    have hw' : n (t w) = v := neg_injective h.symm
    refine ⟨(2 : ZMod 3)⁻¹ • (w+t w),?_,?_⟩
    · rw [map_smul,map_add,invol,add_comm (t w) w]
    · rw [map_smul,map_add,hw,hw',← two_smul (ZMod 3) v,smul_smul,inv_mul_cancel₀ (by decide),one_smul]

/-- A reflection-fixed preimage is unique. -/
theorem fixed_preimage_unique (t n : V →ₗ[ZMod 3] V)
    (kerneg : ∀ w, n w = 0 → t w = -w) {v w : V}
    (hv : t v=v) (hw : t w=w) (same : n v=n w) : v=w := by
  apply sub_eq_zero.mp
  exact opposite_eigen_zero t (v-w) (by simp [hv,hw])
    (kerneg _ (by simp [same]))

/-- The two known quadratic first moments give the bounded correction weight its mean. -/
theorem reflected_mean_limit {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Filter.Tendsto a l (nhds 2)) (hb : Filter.Tendsto b l (nhds (4/3))) :
    Filter.Tendsto (fun i => (a i-b i)/(a i-1)) l (nhds (2/3)) := by
  have hc : Filter.Tendsto (fun _ : ι => (1 : ℝ)) l (nhds 1) := tendsto_const_nhds
  convert (ha.sub hb).div (ha.sub hc) (by norm_num) using 1 <;> first | rfl | norm_num

/-- Count the degree-nine fields using the real mirror and its rank jump. -/
theorem real_nonic_fiber (s : ℚ) (jump : Bool) :
    let t := if jump then 3*s else s
    (t-1)*(t-3)/12 = ((s-1)/2)*((s-3)/6 + if jump then 4*s/3 else 0) := by
  cases jump <;> dsimp <;> ring

end Syxtek.CohenLenstra.MirrorCupFibers
