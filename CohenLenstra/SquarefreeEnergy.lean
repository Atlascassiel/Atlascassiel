import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Extracting the squarefree part of a grouped quadratic twist.
Finite identities and exponent balances for the analytic argument in SquarefreeEnergy.md.
Syxtek (Atlascassiel), with Codex. -/

namespace Syxtek.SquarefreeEnergy

/- The next nine lemmas come from ShortTwistEnergy.lean. Keeping the proofs here
makes this source self-contained with the conjecture's original import. -/
namespace TwistInput
open Filter
open scoped Classical
noncomputable section

/-- Strip every prime dividing the test integer, and record its gcd separately. -/
def mark (n a : ℕ) : ℤ := jacobiSym n (a / a.gcd n)
/-- The conductor of the pair for odd squarefree moduli in one residue class. -/
def cond (a b : ℕ) : ℕ := (a / a.gcd b) * (b / a.gcd b)

theorem remaining {a : ℕ} (ha : Squarefree a) (n : ℕ) :
    Nat.Coprime n (a / a.gcd n) := by
  have hg := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero ha.ne_zero)
  have h₁ : (a.gcd n).Coprime (a / a.gcd n) :=
    Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a n)]; exact ha)
  have h₂ := Nat.coprime_div_gcd_div_gcd hg
  have hh := (h₁.symm.mul_right h₂).symm
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a n)] at hh
  exact hh

theorem jacobi_square {n a : ℕ} (h : n.Coprime a) :
    jacobiSym (n : ℤ) a ^ 2 = 1 :=
  jacobiSym.sq_one (by simpa only [Int.gcd, Int.natAbs_natCast] using h.gcd_eq_one)

theorem mark_square {a : ℕ} (ha : Squarefree a) (n : ℕ) : mark n a ^ 2 = 1 :=
  jacobi_square (remaining ha n)

theorem positive_div {a b : ℕ} (ha : a ≠ 0) (h : b ∣ a) : a / b ≠ 0 := by
  intro hz
  apply ha
  have hh := Nat.mul_div_cancel' h
  simpa only [hz, mul_zero, eq_comm] using hh

theorem index_eq {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : jacobiSym n (cond a b) ≠ 0) : a.gcd n = b.gcd n := by
  let g := a.gcd b
  have hu : a / g ≠ 0 := positive_div ha (Nat.gcd_dvd_left _ _)
  have hv : b / g ≠ 0 := positive_div hb (Nat.gcd_dvd_right _ _)
  have hc : (cond a b).Coprime n := by
    apply Nat.Coprime.symm
    apply Nat.coprime_iff_gcd_eq_one.mpr
    by_contra hh
    exact h (jacobiSym.eq_zero_iff.mpr
      ⟨mul_ne_zero hu hv, by simpa only [Int.gcd, Int.natAbs_natCast] using hh⟩)
  have h₁ : (a/g).Coprime n := hc.coprime_dvd_left (dvd_mul_right _ _)
  have h₂ : (b/g).Coprime n := hc.coprime_dvd_left (dvd_mul_left _ _)
  have he₁ := h₁.gcd_mul_right_cancel g
  have he₂ := h₂.gcd_mul_right_cancel g
  rw [Nat.mul_div_cancel' (show g ∣ a from Nat.gcd_dvd_left _ _)] at he₁
  rw [Nat.mul_div_cancel' (show g ∣ b from Nat.gcd_dvd_right _ _)] at he₂
  exact he₁.trans he₂.symm

theorem same_index {a b n : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (he : a.gcd n = b.gcd n) :
    mark n a * mark n b = jacobiSym n (cond a b) := by
  let g := a.gcd b
  let s := a.gcd n
  have hs : s ∣ g :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (by change a.gcd n ∣ b; rw [he]; exact Nat.gcd_dvd_left _ _)
  have h₁ : g ∣ a := Nat.gcd_dvd_left _ _
  have h₂ : g ∣ b := Nat.gcd_dvd_right _ _
  let : NeZero (a / g) := ⟨positive_div ha.ne_zero h₁⟩
  let : NeZero (b / g) := ⟨positive_div hb.ne_zero h₂⟩
  let : NeZero (g / s) := ⟨positive_div (Nat.gcd_pos_of_pos_left b
    (Nat.pos_of_ne_zero ha.ne_zero)).ne' hs⟩
  have split (x : ℕ) (hx : g ∣ x) : x / s = g / s * (x / g) := by
    calc
      _ = (x / g * g) / s := by rw [Nat.div_mul_cancel hx]
      _ = _ := by rw [Nat.mul_div_assoc _ hs, mul_comm]
  have hc : n.Coprime (g/s) := (remaining ha n).of_dvd_right
    (dvd_of_mul_right_eq (a/g) (split a h₁).symm)
  change jacobiSym n (a/s) * jacobiSym n (b/b.gcd n) =
    jacobiSym n (a/g * (b/g))
  rw [← he, split a h₁, split b h₂, jacobiSym.mul_right, jacobiSym.mul_right,
      jacobiSym.mul_right, mul_mul_mul_comm, ← sq, jacobi_square hc, one_mul]

/-- Two stripped signs in the same gcd class restore the full primitive character. -/
theorem common_part {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (n : ℕ) :
    (if a.gcd n = b.gcd n then mark n a * mark n b else 0) =
      jacobiSym n (cond a b) := by
  by_cases he : a.gcd n = b.gcd n
  · exact (if_pos he).trans (same_index ha hb he)
  · rw [if_neg he]
    exact (of_not_not fun hn => he (index_eq ha.ne_zero hb.ne_zero hn)).symm

/-- Square the linear sums in each gcd class, then add. -/
def energy (s : Finset ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ s.image (fun a => a.gcd n), (∑ a ∈ s with a.gcd n = j, f a * mark n a)^2

theorem regroup (s : Finset ℕ) (F : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ s.image (fun a => a.gcd n), (∑ a ∈ s with a.gcd n = j, F a)^2) =
      ∑ a ∈ s, ∑ b ∈ s, if a.gcd n = b.gcd n then F a * F b else 0 := by
  have hi : ∀ a ∈ s, a.gcd n ∈ s.image (fun b => b.gcd n) :=
    fun a ha => Finset.mem_image_of_mem _ ha
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := fun a => a.gcd n) hi
    (fun a => ∑ b ∈ s, if a.gcd n = b.gcd n then F a * F b else 0))
  apply Finset.sum_congr rfl
  intro j _
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_filter, (Finset.mem_filter.mp ha).2]
  simp only [eq_comm]

/-- The diagonal has weight one for every n, even at primes dividing both moduli. -/
theorem expand_energy (s : Finset ℕ) (f : ℕ → ℤ) (n : ℕ) (hs : ∀ a ∈ s, Squarefree a) :
    energy s f n = ∑ a ∈ s, ∑ b ∈ s, f a * f b * jacobiSym n (cond a b) := by
  rw [energy, regroup s (fun a => f a * mark n a)]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [← common_part (hs a ha) (hs b hb) n, mul_ite, mul_zero, mul_mul_mul_comm]

end
end TwistInput

open ArithmeticFunction TwistInput
open scoped Classical
noncomputable section

/-- A square inserted into the numerator removes precisely the noncoprime conductors. -/
theorem square_mask (m v t : ℕ) (ht : t ≠ 0) :
    jacobiSym ((m : ℤ) * v ^ 2) t =
      if v.Coprime t then jacobiSym m t else 0 := by
  rw [jacobiSym.mul_left, sq, jacobiSym.mul_left, ← sq]
  by_cases h : v.Coprime t
  · have hs : jacobiSym (v : ℤ) t ^ 2 = 1 :=
      jacobiSym.sq_one (by simpa only [Int.gcd, Int.natAbs_natCast] using h.gcd_eq_one)
    rw [if_pos h, hs, mul_one]
  · have hz : jacobiSym (v : ℤ) t = 0 := jacobiSym.eq_zero_iff.mpr
      ⟨ht, by simpa only [Int.gcd, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one] using h⟩
    rw [if_neg h, hz, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- Include k precisely when it is a multiple of the requested gcd label. -/
def coeff (a k : ℕ) : ℤ := if a ∣ k then moebius (k / a) else 0

theorem mu_sum (n : ℕ) :
    (∑ d ∈ n.divisors, moebius d) = if n = 1 then (1 : ℤ) else 0 := by
  rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply]

theorem divisor_delta (a n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ n.divisors, coeff a k) = if n = a then (1 : ℤ) else 0 := by
  by_cases ha : a ∣ n
  · have ha0 : a ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp ha)
    have he : a * (n / a) = n := Nat.mul_div_cancel' ha
    have hn' : n / a ≠ 0 := by intro h; rw [h, mul_zero] at he; exact hn he.symm
    have hi : (n / a).divisors.image (fun b => a * b) =
        n.divisors.filter (fun k => a ∣ k) := by
      ext k
      simp only [Finset.mem_image, Nat.mem_divisors, Finset.mem_filter, hn, hn',
        ne_eq, not_false_eq_true, and_true]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨(Nat.dvd_div_iff_mul_dvd ha).mp hb, dvd_mul_right _ _⟩
      · rintro ⟨hk,b,hb⟩
        exact ⟨b, (Nat.dvd_div_iff_mul_dvd ha).mpr (hb ▸ hk), hb.symm⟩
    have hh : n / a = 1 ↔ n = a := by
      constructor
      · intro h; rw [h, mul_one] at he; exact he.symm
      · rintro rfl; exact Nat.div_self (Nat.pos_of_ne_zero hn)
    unfold coeff
    rw [← Finset.sum_filter, ← hi, Finset.sum_image]
    · simp only [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]
      simp only [mu_sum, hh]
    · intro i _ j _ hij
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0) hij
  · rw [if_neg (show n ≠ a by rintro rfl; exact ha (dvd_refl _))]
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg fun h => ha (h.trans (Nat.mem_divisors.mp hk).1)

/-- Sums over exact gcd classes and sums over multiples. -/
def exactClass (s : Finset ℕ) (F : ℕ → ℤ) (v a : ℕ) : ℤ :=
  ∑ t ∈ s with v.gcd t = a, F t

def multiples (s : Finset ℕ) (F : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ t ∈ s with k ∣ t, F t

theorem recover_class (s : Finset ℕ) (F : ℕ → ℤ) (v a : ℕ) (hv : v ≠ 0) :
    exactClass s F v a = ∑ k ∈ v.divisors, coeff a k * multiples s F k := by
  simp only [exactClass, multiples, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm (s := v.divisors)]
  apply Finset.sum_congr rfl
  intro t _
  have hf : v.divisors.filter (fun k => k ∣ t) = (v.gcd t).divisors := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, Nat.dvd_gcd_iff]
    have hn : v.gcd t ≠ 0 := Nat.gcd_ne_zero_left hv
    tauto
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, hf, ← Finset.sum_mul, divisor_delta _ _ (Nat.gcd_ne_zero_left hv)]
  simp only [ite_mul, one_mul, zero_mul]

theorem coeff_bound (a k : ℕ) : coeff a k ^ 2 ≤ 1 := by
  unfold coeff
  split
  · rw [moebius_sq]
    split <;> norm_num
  · norm_num

theorem class_bound (s : Finset ℕ) (F : ℕ → ℤ) (v a : ℕ) (hv : v ≠ 0) :
    exactClass s F v a ^ 2 ≤
      (v.divisors.card : ℤ) * ∑ k ∈ v.divisors, multiples s F k ^ 2 := by
  rw [recover_class _ _ _ _ hv]
  refine (Finset.sum_mul_sq_le_sq_mul_sq v.divisors (coeff a) (multiples s F)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum (s := v.divisors) (fun k _ => coeff_bound a k))

theorem class_energy_bound (s : Finset ℕ) (F : ℕ → ℤ) (v : ℕ) (hv : v ≠ 0) :
    (∑ a ∈ v.divisors, exactClass s F v a ^ 2) ≤
      (v.divisors.card : ℤ) ^ 2 * ∑ k ∈ v.divisors, multiples s F k ^ 2 := by
  have h := Finset.sum_le_sum (s := v.divisors) (fun a _ => class_bound s F v a hv)
  simpa only [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc] using h

/-- The square factor only refines a gcd partition of the original moduli. -/
theorem mask_as_gcd {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (v : ℕ) :
    jacobiSym v (TwistInput.cond a b) ^ 2 =
      if v.gcd a = v.gcd b then 1 else 0 := by
  rw [← common_part ha hb, Nat.gcd_comm v a, Nat.gcd_comm v b]
  split
  · rw [mul_pow, mark_square ha, mark_square hb, one_mul]
  · norm_num

theorem square_partition (s : Finset ℕ) (f : ℕ → ℤ) (u v : ℕ)
    (hs : ∀ a ∈ s, Squarefree a) (hv : v ≠ 0) :
    energy s f (u*v^2) =
      ∑ a ∈ v.divisors, energy (s.filter (fun t => v.gcd t = a)) f u := by
  have hd : ∀ t ∈ s, v.gcd t ∈ v.divisors :=
    fun t _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hv⟩
  rw [expand_energy s f _ hs]
  refine Eq.trans (Finset.sum_fiberwise_of_maps_to (g := fun t => v.gcd t) hd
    (fun a => ∑ b ∈ s, f a * f b * jacobiSym ↑(u*v^2) (TwistInput.cond a b))).symm ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [expand_energy _ _ _ (fun a ha => hs a (Finset.mem_filter.mp ha).1)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, sq (v : ℤ), jacobiSym.mul_left,
    ← sq, mask_as_gcd (hs a (Finset.mem_filter.mp ha).1) (hs b hb), (Finset.mem_filter.mp ha).2]
  simp only [mul_ite, mul_one, mul_zero, eq_comm]

/-- A row of the twist with only the squarefree-part label r retained. -/
def row (f : ℕ → ℤ) (u r t : ℕ) : ℤ :=
  if t.gcd u = r then f t * mark u t else 0

theorem divisor_energy (s : Finset ℕ) (f : ℕ → ℤ) (u : ℕ) (hu : u ≠ 0) :
    energy s f u = ∑ r ∈ u.divisors, (∑ t ∈ s, row f u r t) ^ 2 := by
  have hi : s.image (fun a => a.gcd u) ⊆ u.divisors := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hr
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hu⟩
  simp only [energy, row, ← Finset.sum_filter]
  apply Finset.sum_subset hi
  intro r _ hr
  have hh : s.filter (fun t => t.gcd u = r) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht', he⟩ := Finset.mem_filter.mp ht
    exact hr (Finset.mem_image.mpr ⟨t, ht', he⟩)
  rw [hh, Finset.sum_empty]
  norm_num

theorem split_energy (s : Finset ℕ) (f : ℕ → ℤ) (u v : ℕ)
    (hs : ∀ a ∈ s, Squarefree a) (hu : u ≠ 0) (hv : v ≠ 0) :
    energy s f (u*v^2) =
      ∑ r ∈ u.divisors, ∑ a ∈ v.divisors, exactClass s (row f u r) v a ^ 2 := by
  rw [square_partition s f u v hs hv, Finset.sum_comm (s := u.divisors)]
  apply Finset.sum_congr rfl
  intro a _
  exact divisor_energy _ _ _ hu

theorem bound_energy (s : Finset ℕ) (f : ℕ → ℤ) (u v : ℕ)
    (hs : ∀ a ∈ s, Squarefree a) (hu : u ≠ 0) (hv : v ≠ 0) :
    energy s f (u*v^2) ≤ (v.divisors.card : ℤ)^2 *
      ∑ r ∈ u.divisors, ∑ k ∈ v.divisors, multiples s (row f u r) k ^ 2 := by
  rw [split_energy s f u v hs hu hv, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => class_energy_bound s (row f u r) v hv

/-- Restricting by a divisor k converts the exact r row to an ordinary twisted sum.
The least common multiple accounts for primes dividing both labels. -/
theorem row_to_twist (s : Finset ℕ) (f : ℕ → ℤ) (u r k : ℕ)
    (hs : ∀ a ∈ s, Squarefree a) (hr : r ∣ u) :
    multiples s (row f u r) k =
      ∑ t ∈ s with r.lcm k ∣ t, f t * jacobiSym u (t / r) := by
  simp only [multiples, Finset.sum_filter, row, Nat.lcm_dvd_iff]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hr' : r ∣ t
  · by_cases he : t.gcd u = r
    · simp only [he, if_true, mark, hr', true_and]
    · have hh : ¬u.Coprime (t/r) := by
        intro hc
        have h1 := hc.symm.gcd_mul_right_cancel r
        rw [Nat.mul_div_cancel' hr'] at h1
        exact he (h1.trans (Nat.gcd_eq_left hr))
      have hz : jacobiSym u (t/r) = 0 :=
        jacobiSym.eq_zero_iff.mpr ⟨positive_div (hs t ht).ne_zero hr',
          by simpa only [Int.gcd, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one] using hh⟩
      simp only [if_neg he, hz, mul_zero, ite_self]
  · have he : t.gcd u ≠ r := fun h => hr' (h ▸ Nat.gcd_dvd_left t u)
    simp only [if_neg he, hr', false_and, if_false, ite_self]

/-- If n=u*v² with u squarefree, inclusion-exclusion over the divisors
of v is exactly the squarefree restriction on n. -/
theorem squarefree_iff_one {u : ℕ} (hu : Squarefree u) (v : ℕ) :
    Squarefree (u*v^2) ↔ v = 1 := by
  constructor
  · intro hs
    have h : IsUnit v := hs v (by rw [sq]; exact dvd_mul_left _ _)
    exact Nat.isUnit_iff.mp h
  · rintro rfl
    simpa using hu

theorem squarefree_select {u : ℕ} (hu : Squarefree u) (v : ℕ) :
    (∑ k ∈ v.divisors, moebius k) =
      if Squarefree (u*v^2) then (1 : ℤ) else 0 := by
  simp only [mu_sum, squarefree_iff_one hu]

/-- Interpolation at small squarefree parts. The losses from large gcd labels
cancel exactly with the large sieve estimate. -/
theorem balance_core {z X U R K : ℝ} (hz : 0 ≤ z) (hu : 0 < U)
    (hr : 0 < R) (hk : 0 < K)
    (ha : z^3 * X^2 ≤ U^4 * R^12 * K)
    (hb : z*U*R*K^2 ≤ 1) :
    z^15 * X^2 * U^8 * K^23 ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show 0 < U^4 * R^12 * K by positivity)
  calc
    _ = (z^3 * X^2) * (z*U*R*K^2)^12 := by ring
    _ ≤ (U^4 * R^12 * K) * 1^12 := by gcongr
    _ = _ := by ring

end
end Syxtek.SquarefreeEnergy
