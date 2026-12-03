import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.PrimeIdealTranslations

theorem prefix_in_window (ps : List ℝ) (T h a : ℝ) (ha : 0 < a)
    (hstart : T*a < h) (hfull : h ≤ T*(a*ps.prod))
    (hps : ∀ p ∈ ps, 1 ≤ p ∧ p ≤ T) :
    ∃ u v : List ℝ, ps = u ++ v ∧ h ≤ T*(a*u.prod) ∧ a*u.prod ≤ h := by
  induction ps generalizing a with
  | nil =>
    simp only [List.prod_nil, mul_one] at hfull
    linarith
  | cons p ps ih =>
    obtain ⟨hp, hT⟩ := hps p (by simp)
    have hstep : a*p ≤ T*a := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hT ha.le
    by_cases reached : h ≤ T*(a*p)
    · exact ⟨[p], ps, by simp, by simpa using reached, by simpa using hstep.trans hstart.le⟩
    · have hrest : h ≤ T*((a*p)*ps.prod) := by simpa [mul_assoc] using hfull
      have htail : ∀ q ∈ ps, 1 ≤ q ∧ q ≤ T := fun q hq => hps q (by simp [hq])
      obtain ⟨u,v,huv,hlo,hhi⟩ :=
        ih (a := a*p) (mul_pos ha (by linarith)) (lt_of_not_ge reached) hrest htail
      exact ⟨p::u, v, by simp [huv], by simpa [mul_assoc] using hlo,
        by simpa [mul_assoc] using hhi⟩

theorem squarefree_local_loss (p : ℚ) (hp : 1 < p) :
    1-(1-1/p)*(p/(2*(p+1))+p/(p+1)^2) = 1/2+2/(p+1)^2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p+1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
  ring

theorem symmetric_sum_step (s n j u v w : ℝ) (hs : 0 < s) (hn : 0 ≤ n)
    (hj : 1 ≤ j) (hu : 0 ≤ u) (hv : 0 ≤ v) (hprev : s*u ≤ 2*j*v)
    (hsize : 4*n*j ≤ s^2) (hrec : (j+1)*w = s*v-(n-j+1)*u) :
    s*v ≤ 2*(j+1)*w := by
  have h₁ := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 2*n by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hsize hv
  have hb : 2*n*u ≤ s*v := by
    by_contra! h
    have hc := mul_lt_mul_of_pos_left h hs
    nlinarith only [h₁,h₂,hc]
  have h₃ := mul_nonneg (sub_nonneg.mpr hj) hu
  nlinarith only [hrec,hb,h₃]

theorem one_prime_height (r z p h : ℝ) (hr : 0 < r) (hp : 0 < p)
    (hwindow : z < r*p) (hprime : p ≤ z) (hlo : z ≤ h) (hhi : h < r*z) :
    1 ≤ h/p ∧ h/p < r^2 := by
  constructor
  · apply (le_div_iff₀ hp).2
    simpa using hprime.trans hlo
  · apply (div_lt_iff₀ hp).2
    have hx := mul_lt_mul_of_pos_left hwindow hr
    nlinarith only [hx, hhi]

end Syxtek.CohenLenstra.PrimeIdealTranslations
