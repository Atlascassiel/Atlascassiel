import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# A uniform tail bound for a geometric phase

For a phase of norm one, a decreasing nonnegative weight bounds every
finite tail after multiplication by one minus the phase. The same bound
passes to a convergent series and then to a boundary parameter.
-/

namespace CohenLenstraWork.FourierBoundaryTail

open Complex Filter Finset Topology

theorem finite_tail (z : ℂ) (hz : ‖z‖ = 1) (w : ℕ → ℝ)
    (fall : Antitone w) (pos : ∀ n, 0 ≤ w n) (N m : ℕ) :
    ‖(1-z) * ∑ k ∈ range m, z^(N+k+1) * (w (N+k) : ℂ)‖ ≤ 2*w N := by
  let t (m : ℕ) := (1-z) * (∑ k ∈ range m, z^(N+k+1) * (w (N+k) : ℂ)) +
    z^(N+m+1) * (w (N+m) : ℂ)
  have step (k : ℕ) : t (k+1) =
      t k + z^(N+k+2) * ((w (N+k+1) - w (N+k) : ℝ) : ℂ) := by
    simp only [t,sum_range_succ,Nat.add_succ,ofReal_sub,pow_succ]
    ring
  have bound (m : ℕ) : ‖t m‖ ≤ 2*w N - w (N+m) := by
    induction m with
    | zero =>
      simp only [t,range_zero,sum_empty,mul_zero,zero_add,Nat.add_zero,norm_mul,norm_pow,hz,
        one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos N)]
      linarith
    | succ k ih =>
      rw [step]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (fall (Nat.le_succ _)))]
      change ‖t k‖ + -(w (N+k+1)-w (N+k)) ≤ 2*w N-w (N+k+1)
      linarith only [ih]
  have normLast : ‖z^(N+m+1) * (w (N+m) : ℂ)‖ = w (N+m) := by
    rw [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos _)]
  have h := norm_sub_le (t m) (z^(N+m+1)*(w (N+m) : ℂ))
  rw [show t m - z^(N+m+1)*(w (N+m) : ℂ) = _ by exact add_sub_cancel_right _ _,normLast] at h
  linarith only [bound m,h]

theorem series_tail (z : ℂ) (hz : ‖z‖ = 1) (w : ℕ → ℝ)
    (fall : Antitone w) (pos : ∀ n, 0 ≤ w n) {L : ℂ}
    (h : HasSum (fun n : ℕ ↦ z^(n+1)*(w n : ℂ)) L) (N : ℕ) :
    ‖(1-z)*(L - ∑ n ∈ range N, z^(n+1)*(w n : ℂ))‖ ≤ 2*w N := by
  let f (n : ℕ) := z^(n+1)*(w n : ℂ)
  have e : Tendsto (fun m : ℕ ↦ ∑ n ∈ range (N+m), f n) atTop (𝓝 L) :=
    h.tendsto_sum_nat.comp (tendsto_atTop.mpr fun b ↦
      (eventually_ge_atTop b).mono (fun m hm ↦ (show b ≤ N+m by omega)))
  apply le_of_tendsto' ((e.sub_const (∑ n ∈ range N, f n)).const_mul (1-z)).norm
  intro m
  simp only [sum_range_add,add_sub_cancel_left,f]
  exact finite_tail z hz w fall pos N m

theorem boundary_estimate {α : Type*} {l : Filter α} [l.NeBot]
    (z : ℂ) (hz : ‖z‖=1) (w : α → ℕ → ℝ) (w₀ : ℕ → ℝ) (F : α → ℂ) (L : ℂ)
    (hw : ∀ n, Tendsto (fun a ↦ w a n) l (𝓝 (w₀ n))) (hF : Tendsto F l (𝓝 L))
    (h : ∀ᶠ a in l, Antitone (w a) ∧ (∀ n, 0 ≤ w a n) ∧
      HasSum (fun n : ℕ ↦ z^(n+1) * (w a n : ℂ)) (F a)) (N : ℕ) :
    ‖(1-z)*(L - ∑ n ∈ range N, z^(n+1)*(w₀ n : ℂ))‖ ≤ 2*w₀ N := by
  have finite := tendsto_finsetSum (range N) (fun n _ ↦
    (continuous_ofReal.continuousAt.tendsto.comp (hw n)).const_mul (z^(n+1)))
  apply le_of_tendsto_of_tendsto ((hF.sub finite).const_mul (1-z)).norm ((hw N).const_mul 2)
  filter_upwards [h] with a ha using series_tail z hz _ ha.1 ha.2.1 ha.2.2 N

end CohenLenstraWork.FourierBoundaryTail
