import FormalConjectures.Wikipedia.CohenLenstraHeuristics

-- uses note #2471842 (RayProjection)
/-! Separating primitive directions from changes of scale on integer rays. -/

namespace Syxtek.RayProjection

def takeD (s : Finset ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ n ∈ s, if d ∣ n then f n else 0

theorem six (s : Finset ℕ) (f : ℕ → ℝ) (a b c d e : ℝ) :
    1728 * (∑ n ∈ s, (if 4 ∣ n then c else if 2 ∣ n then b else a) *
      (if 3 ∣ n then e else d) * f n) =
    (56*a+7*b+c)*(26*d+e)*takeD s f 1 +
    216*(b-a)*d*(8*takeD s f 2-takeD s f 1) +
    64*a*(e-d)*(27*takeD s f 3-takeD s f 1) +
    27*(c-b)*d*(64*takeD s f 4-takeD s f 1) +
    8*(b-a)*(e-d)*(216*takeD s f 6-takeD s f 1) +
    (c-b)*(e-d)*(1728*takeD s f 12-takeD s f 1) := by
  unfold takeD
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have h6 : 6 ∣ n ↔ 2 ∣ n ∧ 3 ∣ n := by omega
  have h12 : 12 ∣ n ↔ 4 ∣ n ∧ 3 ∣ n := by omega
  by_cases h4 : 4 ∣ n
  · have h2 : 2 ∣ n := by omega
    by_cases h3 : 3 ∣ n <;> simp [h6, h12, h4, h2, h3] <;> ring
  · by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;>
      simp [h6, h12, h4, h2, h3] <;> ring

theorem quotient_three (t z P N : ℤ)
    (ht : t = 9*(3*z-1)*P-z*N) :
    26*t+(9-z)*N = 9*(3*z-1)*(26*P-N) := by
  rw [ht]
  ring

theorem center_two (a b c z : ℂ) :
    7*(a+(b-a)*z+(c-b)*z^2)-c*(8*z^2-z) =
    (1-z)*(7*a+z*(7*b+c)) := by ring

theorem center_three (d e t : ℂ) :
    26*(d+(e-d)*t)-e*(27*t-1) = (1-t)*(26*d+e) := by ring

theorem exceptional (z : ℂ) (hz : 4*z ≠ 1) : -112+448*z ≠ 0 := by
  intro he
  apply hz
  linear_combination he / 112

end Syxtek.RayProjection
