import CohenLenstra.SurjectionMoments
import Mathlib.Tactic

/-! # The quadratic and cubic rank moments at three

Hasse's fiber count and Gerth's rank theorem are the arithmetic inputs.
The result identifies the ordinary moments at adjacent ranks.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical
open Filter

theorem cubic_frame_shift (k : ℕ) (u : ℝ) :
    momentFactor 3 (k+1) (3*u) = (3*u-1) * 3^k * momentFactor 3 k u := by
  have step (j : ℕ) (v : ℝ) :
      momentFactor 3 (j+1) v = momentFactor 3 j v * (v-3^j) := by
    simp [momentFactor,Finset.prod_range_succ]
  induction k with
  | zero => simp [momentFactor]
  | succ k ih =>
    rw [step (k+1) (3*u),ih,step k u,pow_succ]
    ring

/-- The inner sum ranges over the cubic fields with one discriminant. -/
theorem cubic_frame_sum {D : Type*} [Fintype D] (F : D → Type*) [∀ d, Fintype (F d)]
    (T : D → ℝ) (U : ∀ d, F d → ℝ)
    (hasse : ∀ d, T d = 1 + 2 * Fintype.card (F d))
    (gerth : ∀ d f, T d = 3 * U d f) (k : ℕ) :
    ∑ d, momentFactor 3 (k+1) (T d) =
      2 * 3^k * (∑ d, ∑ f, momentFactor 3 k (U d f)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : Nonempty (F d)
  · obtain ⟨f⟩ := h
    have equal (g : F d) : U d g = U d f := by linarith [gerth d g,gerth d f]
    have row : (∑ g, momentFactor 3 k (U d g)) =
        (Fintype.card (F d) : ℝ) * momentFactor 3 k (U d f) := by
      calc
        _ = ∑ _g : F d, momentFactor 3 k (U d f) :=
          Finset.sum_congr rfl fun g _ => congrArg (momentFactor 3 k) (equal g)
        _ = _ := by simp
    rw [row,gerth d f,cubic_frame_shift]
    have weight : 3*U d f-1 = 2 * Fintype.card (F d) := by linarith [hasse d,gerth d f]
    rw [weight]
    ring
  · let : IsEmpty (F d) := not_nonempty_iff.mp h
    have ht : T d = 1 := by simpa using hasse d
    rw [ht]
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero,momentFactor]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by norm_num)

/-- The ratio of cubic fields to quadratic discriminants tends to one half.
The quadratic elementary moment tends to one exactly when the preceding
cubic elementary moment tends to the inverse power of three. -/
theorem cubic_moment_limit_iff (k : ℕ) (quadratic cubic ratio : ℕ → ℝ)
    (identity : ∀ X, quadratic X = 2 * 3^k * ratio X * cubic X)
    (density : Tendsto ratio atTop (nhds (1/2 : ℝ))) :
    Tendsto quadratic atTop (nhds 1) ↔ Tendsto cubic atTop (nhds ((3:ℝ)^k)⁻¹) := by
  have scale : Tendsto (fun X => 2 * (3:ℝ)^k * ratio X) atTop (nhds ((3:ℝ)^k)) := by
    convert (tendsto_const_nhds (x := 2 * (3:ℝ)^k)).mul density using 1
    ring_nf
  have nz : (3:ℝ)^k ≠ 0 := by positivity
  constructor
  · intro h
    have nonzero := scale.eventually_ne nz
    have divided := h.div scale nz
    rw [one_div] at divided
    apply divided.congr'
    filter_upwards [nonzero] with X hX
    change quadratic X / (2 * 3^k * ratio X) = cubic X
    rw [identity X]
    exact mul_div_cancel_left₀ _ hX
  · intro h
    have product := scale.mul h
    rw [mul_inv_cancel₀ nz] at product
    exact product.congr fun X => (identity X).symm

end Syxtek.CohenLenstra
