import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! A sum of squares with the common part of the two moduli removed.
The Poisson calculation and bounds for cubic field counts are separate written arguments.
Syxtek (Atlascassiel), with Codex. -/

namespace Syxtek.ShortTwistEnergy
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

theorem diagonal {a : ℕ} (ha : Squarefree a) (n : ℕ) :
    jacobiSym n (cond a a) = 1 := by
  rw [← common_part ha ha n, if_pos rfl, ← sq, mark_square ha]

theorem off_diagonal (s : Finset ℕ) (f : ℕ → ℤ) (n : ℕ) (hs : ∀ a ∈ s, Squarefree a) :
    energy s f n - (∑ a ∈ s, f a ^ 2) =
    ∑ a ∈ s, ∑ b ∈ s.erase a, f a * f b * jacobiSym n (cond a b) := by
  rw [expand_energy s f n hs, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have h := Finset.sum_erase_add _ (fun b => f a * f b * jacobiSym n (cond a b)) ha
  rw [← h, diagonal (hs a ha), mul_one, sq, add_sub_cancel_right]

theorem cubic_identity (m : ℤ) :
    (2*m-1)^2 = 1 + 4*m*(m-1) := by ring

theorem count_planes (s : Finset ℕ) (m r : ℕ → ℤ)
    (h : ∀ a ∈ s, m a * (m a - 1) = 12 * r a) :
    (∑ a ∈ s, (2 * m a - 1)^2) = (s.card : ℤ) + 48 * ∑ a ∈ s, r a := by
  have hi (a : ℕ) (ha : a ∈ s) : (2*m a-1)^2 = 1 + 48*r a := by
    rw [cubic_identity]
    linear_combination 4 * h a ha
  rw [Finset.sum_congr rfl hi, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem two_estimates (a u v b e : ℝ) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (h : |a| ≤ u + b) (k : |a| ≤ v + e) :
    a^2 ≤ 2*u^2 + 2*min (b^2) (v*b + e^2) := by
  have h1 : a^2 ≤ 2*u^2 + 2*b^2 := by
    nlinarith [sq_abs a, pow_le_pow_left₀ (abs_nonneg a) h 2, sq_nonneg (u-b)]
  rcases le_total (b^2) (v*b + e^2) with hsmall|hbig
  · rw [min_eq_left hsmall]
    exact h1
  · rw [min_eq_right hbig]
    rcases le_total b v with hl|hr
    · nlinarith [mul_le_mul_of_nonneg_right hl hb, sq_nonneg e]
    · nlinarith [mul_le_mul_of_nonneg_left hr hv, sq_abs a,
        pow_le_pow_left₀ (abs_nonneg a) k 2, sq_nonneg (v-e), sq_nonneg u]

/-- Balance the two estimates for the errors involving a nonzero dual frequency. -/
theorem balance_twisted {z X M H : ℝ} (hz : 0 ≤ z) (hx : 0 < X)
    (hm : 0 < M) (hh : 0 ≤ H)
    (h₁ : z^3 * X^2 ≤ H^7 * M^4) (h₂ : z^3 * X * M ≤ H^5) :
    z^15 * X^6 ≤ H^27 := by
  apply le_of_mul_le_mul_right _ (show 0 < M^4 by positivity)
  calc
    _ = (z^3*X^2) * (z^3*X*M)^4 := by ring
    _ ≤ H^7*M^4 * (H^5)^4 := by gcongr
    _ = _ := by ring

/-- Balance the untwisted errors against the original squared norm. -/
theorem balance_norm {z X M H : ℝ} (hz : 0 ≤ z)
    (hm : 0 < M) (hh : 0 ≤ H)
    (h₁ : z^3 * X^2 ≤ H^3 * M^4) (h₂ : z * M ≤ H) :
    z^7 * X^2 ≤ H^7 := by
  apply le_of_mul_le_mul_right _ (show 0 < M^4 by positivity)
  calc
    _ = (z^3*X^2) * (z*M)^4 := by ring
    _ ≤ H^3*M^4 * H^4 := by gcongr
    _ = _ := by ring

/-- A relative comparison suffices, even if no upper bound on the second moment is assumed. -/
theorem transport (a b : ℕ → ℝ) (w : ℝ)
    (h : Tendsto (fun i => a i / b i) atTop (nhds 1)) :
    Tendsto a atTop (nhds w) ↔ Tendsto b atTop (nhds w) := by
  have hne := h.eventually_ne (show (1 : ℝ) ≠ 0 from one_ne_zero)
  constructor
  · intro ha
    have hs := ha.div h (show (1 : ℝ) ≠ 0 from one_ne_zero)
    rw [div_one] at hs
    apply hs.congr'
    filter_upwards [hne] with i hi
    change a i / (a i / b i) = b i
    have hn : a i ≠ 0 := fun hz => hi (by rw [hz, zero_div])
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hn]
  · intro hb
    have hs := h.mul hb
    rw [one_mul] at hs
    apply hs.congr'
    filter_upwards [hne] with i hi
    have hn : b i ≠ 0 := fun hz => hi (by rw [hz, div_zero])
    exact div_mul_cancel₀ _ hn

theorem moment_test (score moment : ℕ → ℝ)
    (h : Tendsto (fun i => score i / (1 + moment i)) atTop (nhds 1)) :
    Tendsto score atTop (nhds 2) ↔ Tendsto moment atTop (nhds 1) := by
  rw [transport score (fun i => 1 + moment i) 2 h]
  constructor
  · intro hi
    have hh := hi.sub_const 1
    norm_num at hh
    exact hh
  · intro hi
    simpa only [one_add_one_eq_two] using hi.const_add 1

open CohenLenstraHeuristics NumberField
open scoped NumberField

abbrev population (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

/-- The torsion size in the registered elementary-moment hypothesis. -/
def fieldSize {X : ℕ} (d : population X) : ℕ :=
  letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
  letI : Fact ((d : ℤ) ≠ 1) := ⟨by
    have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
    omega⟩
  let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0))
  Nat.card (powMonoidHom 3 : A →* A).ker

def elementary (X : ℕ) : ℝ :=
  (∑ d : population X, ((∏ i ∈ Finset.range 2, (fieldSize d - 3^i) : ℕ) : ℝ)) /
    (imagQuadRadicandsUpTo X).card

def originalEnergy (X : ℕ) : ℝ :=
  ∑ d : population X, ((fieldSize d : ℝ) - 2)^2

theorem square_identity (t : ℕ) (h : t = 1 ∨ 3 ≤ t) :
    ((t : ℝ) - 2)^2 = 1 + ((∏ i ∈ Finset.range 2, (t - 3^i) : ℕ) : ℝ) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  rcases h with h|h
  · norm_num [h]
  · simp only [Finset.prod_range_zero, one_mul, pow_zero, pow_one, Nat.cast_mul,
      Nat.cast_sub h, Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_one, Nat.cast_ofNat]
    ring

theorem size_cases {X : ℕ} (d : population X) :
    fieldSize d = 1 ∨ 3 ≤ fieldSize d := by
  have aux (A : Type) [CommGroup A] [Finite A] :
      Nat.card (powMonoidHom 3 : A →* A).ker = 1 ∨
        3 ≤ Nat.card (powMonoidHom 3 : A →* A).ker := by
    have hp : IsPGroup 3 (powMonoidHom 3 : A →* A).ker :=
      fun x => ⟨1, by
        rw [pow_one]
        exact Subtype.ext (show (x : A)^3 = 1 from x.property)⟩
    exact hp.card_eq_or_dvd.imp_right (fun hd => Nat.le_of_dvd Nat.card_pos hd)
  unfold fieldSize
  exact aux _

theorem original_ratio (X : ℕ) (hX : (imagQuadRadicandsUpTo X).card ≠ 0) :
    originalEnergy X / (imagQuadRadicandsUpTo X).card = 1 + elementary X := by
  have hx : ((imagQuadRadicandsUpTo X).card : ℝ) ≠ 0 := by exact_mod_cast hX
  unfold originalEnergy elementary
  rw [Finset.sum_congr rfl (fun d _ => square_identity (fieldSize d) (size_cases d)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one, add_div, div_self hx]

theorem nonempty_eventually : ∀ᶠ X : ℕ in atTop, (imagQuadRadicandsUpTo X).card ≠ 0 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (quadFundDisc (-1)).natAbs]
    with X hX hd
  apply Finset.card_ne_zero.mpr
  refine ⟨-1, ?_⟩
  simp only [imagQuadRadicandsUpTo, Finset.mem_filter, Finset.mem_Icc]
  norm_num
  omega

/-- A relative comparison with the actual energy gives a test for the registered
    hypothesis R2.H1.R2.H1 at p = 3 and k = 2. The comparison is an input. -/
theorem second_moment_iff (S : ℕ → ℝ)
    (h : Tendsto (fun X => S X / originalEnergy X) atTop (nhds 1)) :
    Tendsto (fun X => S X / (imagQuadRadicandsUpTo X).card) atTop (nhds 2) ↔
    Tendsto elementary atTop (nhds 1) := by
  apply moment_test
  apply h.congr'
  filter_upwards [nonempty_eventually] with X hx
  rw [← original_ratio X hx, div_div_div_cancel_right₀ (by exact_mod_cast hx :
    ((imagQuadRadicandsUpTo X).card : ℝ) ≠ 0)]

end
end Syxtek.ShortTwistEnergy
