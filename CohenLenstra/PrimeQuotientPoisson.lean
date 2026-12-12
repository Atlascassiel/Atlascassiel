import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! A no-survivor test for the elementary 3-class-group moments.
The distributional estimate for shared lists of primes is a separate written argument.
Syxtek (Atlascassiel), with Codex. -/

namespace Syxtek.PrimeQuotientPoisson
open Filter Topology
open scoped Classical
noncomputable section

/-- An exponential comparison detects the mean, even when no uniform moment
bound has been assumed. -/
theorem empty_iff (P M : ℕ → ℝ) (a : ℝ)
    (h : Tendsto (fun n => P n - Real.exp (-M n)) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 (Real.exp (-a))) ↔ Tendsto M atTop (𝓝 a) :=
  ⟨fun hp =>
    have he : Tendsto (fun n => Real.exp (-M n)) atTop (𝓝 (Real.exp (-a))) := by
      simpa only [sub_sub_cancel, sub_zero] using hp.sub h
    by simpa only [Real.log_exp, neg_neg] using (he.log (Real.exp_pos _).ne').neg,
   fun hm => by simpa only [sub_add_cancel, zero_add] using h.add hm.neg.rexp⟩

open CohenLenstraHeuristics NumberField
open scoped NumberField

/-- The same natural subtractions and population as the registered node R2.H1.R2.H1. -/
def elementary (k X : ℕ) : ℝ :=
  (∑ d : ↥(imagQuadRadicandsUpTo X),
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))
    let t := Nat.card (powMonoidHom 3 : A →* A).ker
    ((∏ i ∈ Finset.range k, (t - 3^i) : ℕ) : ℝ)) /
    (imagQuadRadicandsUpTo X).card

theorem registered_test (k : ℕ) (P : ℕ → ℝ)
    (h : Tendsto (fun X => P X - Real.exp (-elementary k X)) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 (Real.exp (-1))) ↔ Tendsto (elementary k) atTop (𝓝 1) :=
  empty_iff P (elementary k) 1 h

/-- Conditional acceptance probability after observing a surviving kernel.
c is |Aut B| / N and x is the probability that all the split draws hit the kernel. -/
def retain (c x : ℝ) : ℝ := if 0 < x then min 1 (c / x) else 0

theorem retain_cap (c x : ℝ) :
    x * retain c x = if 0 < x then min x c else 0 :=
  if hx : 0 < x then by
    simp only [retain, if_pos hx, mul_min_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']
  else by simp only [retain, if_neg hx, mul_zero]

theorem uniform_cap {c x : ℝ} (hc : 0 ≤ c) : x * retain c x ≤ c :=
  (retain_cap c x).trans_le
    (if hx : 0 < x then by simpa only [if_pos hx] using min_le_right x c
     else by simpa only [if_neg hx] using hc)

/-- The probability mass used by all discarded bases is at most their
combined candidate count times |Aut B| / N. -/
theorem exceptional_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ i ∈ s, x i * retain c (x i)) ≤ (s.card : ℝ) * c :=
  by simpa only [nsmul_eq_mul] using
    s.sum_le_card_nsmul (fun i => x i * retain c (x i)) c (fun i _ => uniform_cap hc)

/-- Binomial partial sums used for the probability of no surviving field. -/
def alt (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (-1 : ℝ)^j * n.choose j

theorem alt_succ (n k : ℕ) :
    alt (n+1) k = (-1 : ℝ)^k * n.choose k :=
  Nat.rec (motive := fun i => alt (n+1) i = (-1 : ℝ)^i * n.choose i)
    (by simp [alt]) (fun i hi =>
      calc
        _ = alt (n+1) i + (-1 : ℝ)^(i+1) * (n+1).choose (i+1) :=
          Finset.sum_range_succ _ _
        _ = (-1 : ℝ)^i * n.choose i +
            ((-1 : ℝ)^i * -1) * ((n.choose i : ℝ) + n.choose (i+1)) :=
          by rw [hi, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
        _ = (-1 : ℝ)^(i+1) * n.choose (i+1) := by ring) k

theorem alt_zero (k : ℕ) : alt 0 k = 1 :=
  by simp [alt, Finset.sum_range_succ', Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]

theorem empty_lower (n k : ℕ) : alt n (2*k+1) ≤ if n = 0 then 1 else 0 :=
  match n with
  | 0 => by simp only [alt_zero, if_true, le_refl]
  | n+1 => by simp [alt_succ, pow_succ, pow_mul]

theorem empty_upper (n k : ℕ) : (if n = 0 then 1 else 0) ≤ alt n (2*k) :=
  match n with
  | 0 => by simp only [alt_zero, if_true, le_refl]
  | n+1 => by simp [alt_succ, pow_mul]

/-- Alternating sum of the expected binomial coefficients through degree k. -/
def partialSum (B : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (-1 : ℝ)^j * B j

theorem partial_limit {B : ℕ → ℕ → ℝ} {a : ℝ}
    (hb : ∀ j, Tendsto (fun X => B X j) atTop (𝓝 (a^j / j.factorial))) (k : ℕ) :
    Tendsto (fun X => partialSum (B X) k) atTop
      (𝓝 (∑ j ∈ Finset.range (k+1), (-a)^j / j.factorial)) :=
  have hi (j : ℕ) :
      Tendsto (fun X => (-1 : ℝ)^j * B X j) atTop (𝓝 ((-a)^j / j.factorial)) := by
    simpa only [← mul_div_assoc, ← mul_pow, neg_one_mul] using (hb j).const_mul ((-1 : ℝ)^j)
  tendsto_finsetSum _ fun j _ => hi j

theorem exp_limit (a : ℝ) :
    Tendsto (fun k => ∑ j ∈ Finset.range (k+1), (-a)^j / j.factorial)
      atTop (𝓝 (Real.exp (-a))) :=
  by simpa only [Real.exp_eq_exp_ℝ, Function.comp_def] using
    ((NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- The void probability from all fixed binomial moments. The bounds can
come from different finite supports at each discriminant cutoff. -/
theorem bonferroni_limit {B : ℕ → ℕ → ℝ} {P : ℕ → ℝ} {a : ℝ}
    (hb : ∀ j, Tendsto (fun X => B X j) atTop (𝓝 (a^j / j.factorial)))
    (lower : ∀ X k, partialSum (B X) (2*k+1) ≤ P X)
    (upper : ∀ X k, P X ≤ partialSum (B X) (2*k)) :
    Tendsto P atTop (𝓝 (Real.exp (-a))) :=
  tendsto_order.mpr
    ⟨fun b h =>
      let ⟨k, hk⟩ := eventually_atTop.mp ((exp_limit a).eventually_const_lt h)
      (((partial_limit hb (2*k+1)).eventually_const_lt (hk (2*k+1) (by omega))).mono
        fun X hX => lt_of_lt_of_le hX (lower X k)),
     fun b h =>
      let ⟨k, hk⟩ := eventually_atTop.mp ((exp_limit a).eventually_lt_const h)
      (((partial_limit hb (2*k)).eventually_lt_const (hk (2*k) (by omega))).mono
        fun X hX => lt_of_le_of_lt (upper X k) hX)⟩

end
end Syxtek.PrimeQuotientPoisson
