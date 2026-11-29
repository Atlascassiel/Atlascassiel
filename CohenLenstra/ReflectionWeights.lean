import Mathlib.Tactic

/-! # Finite cubic-count identities and the sign of the mirror secondary term -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

theorem reflection_cubic_weight_sums {ι : Type*} (S : Finset ι)
    (neg pos : ι → ℝ) (jump : ι → Prop) [DecidablePred jump]
    (mirror : ∀ i ∈ S, 1+2*neg i = if jump i then 3*(1+2*pos i) else 1+2*pos i) :
    (∑ i ∈ S, if jump i then 1+2*neg i else 0) =
        3*((∑ i ∈ S, neg i)-(∑ i ∈ S, pos i)) ∧
    (∑ i ∈ S, if jump i then 0 else 1+2*neg i) =
        S.card - (∑ i ∈ S, neg i) + 3*(∑ i ∈ S, pos i) := by
  constructor
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := mirror i hi
    by_cases hj : jump i <;> simp only [hj,ite_true,ite_false] at h ⊢ <;> linarith
  · rw [show (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) by simp,← Finset.sum_sub_distrib,
        Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := mirror i hi
    by_cases hj : jump i <;> simp only [hj,ite_true,ite_false] at h ⊢ <;> linarith

theorem reflection_secondary_sign (t : ℝ) (ht : 0 < t) (hone : t < 1) (hc : 3*t^3 = 1) :
    0 < 2*(1+t^2+t^3+t^4) - 3*t^2*(1+t+t^2+t^4) := by
  have h : 3*(2*(1+t^2+t^3+t^4)-3*t^2*(1+t+t^2+t^4)) = (1-t)*(4+3*t) := by
    linear_combination (-3*t^3-t-2)*hc
  have hp := mul_pos (sub_pos.mpr hone) (show 0 < 4+3*t by positivity)
  linarith

open Filter

theorem reflection_secondary_limit (fields neg mirrored size scale : ℕ → ℝ) (a b r L : ℝ)
    (hf : Tendsto (fun n => (fields n-6*a*size n)/scale n) atTop (nhds 0))
    (hn : Tendsto (fun n => (neg n-3*a*size n)/scale n) atTop (nhds (-r*b)))
    (hm : Tendsto (fun n => (mirrored n-a*size n)/scale n) atTop (nhds (-b*L))) :
    Tendsto (fun n => (fields n-4*neg n+6*mirrored n)/scale n) atTop (nhds (2*b*(2*r-3*L))) := by
  have h := (hf.sub ((tendsto_const_nhds (x := (4 : ℝ))).mul hn)).add
    ((tendsto_const_nhds (x := (6 : ℝ))).mul hm)
  rw [show (2*b*(2*r-3*L)) = 0-4*(-r*b)+6*(-b*L) by ring]
  apply h.congr
  intro n
  ring

end Syxtek.CohenLenstra
