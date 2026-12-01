import Mathlib

/-! Finite identities for counting exact group types and ranks in short
discriminant intervals. The integer partition is written in columns. -/

namespace Syxtek.CohenLenstra.QuotientResidueTests

def prefixTest (a g : ℕ → ℕ) (j threshold : ℕ) : Prop :=
  (∀ i < j, a i = g i) ∧ threshold ≤ a j

open scoped Classical in
theorem exact_type_from_residues (a g : ℕ → ℕ) (j : ℕ) (ha : Antitone a)
    (hg : Antitone g) (hstop : g (j+1) = 0) :
    (if prefixTest a g j (g j) then (1 : ℤ) else 0) -
    (if prefixTest a g j (g j + 1) then 1 else 0) -
    (if prefixTest a g (j+1) 1 then 1 else 0) =
    (if a = g then 1 else 0) := by
  classical
  have equal_iff : a = g ↔ (∀ i < j, a i = g i) ∧ a j = g j ∧ a (j+1) = 0 := by
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl, hstop⟩
    · rintro ⟨early, last, zero⟩
      funext i
      rcases lt_trichotomy i j with hi | rfl | hi
      · exact early i hi
      · exact last
      · have h₁ := ha (show j+1 ≤ i by omega)
        have h₂ := hg (show j+1 ≤ i by omega)
        omega
  have next : prefixTest a g (j+1) 1 ↔
      (∀ i < j, a i = g i) ∧ a j = g j ∧ 1 ≤ a (j+1) := by
    constructor
    · rintro ⟨h, h₁⟩
      exact ⟨fun i hi => h i (by omega), h j (by omega), h₁⟩
    · rintro ⟨h, last, h₁⟩
      refine ⟨fun i hi => ?_, h₁⟩
      rcases lt_or_eq_of_le (show i ≤ j by omega) with lt | rfl
      · exact h i lt
      · exact last
  rw [if_congr next rfl rfl, if_congr equal_iff rfl rfl]
  by_cases h : ∀ i < j, a i = g i
  · by_cases eq : a j = g j
    · by_cases last : a (j+1) = 0
      · simp [prefixTest, eq, last]
      · have pos : 1 ≤ a (j+1) := by omega
        simp [prefixTest, eq, last, pos]
    · by_cases le : g j ≤ a j
      · have lt : g j+1 ≤ a j := by omega
        simp [prefixTest, eq, le, lt]
      · have lt : ¬ g j+1 ≤ a j := by omega
        simp [prefixTest, eq, le, lt]
  · simp [prefixTest, h]

def gaussian (p : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian p n k + p ^ (k+1) * gaussian p n (k+1)

theorem gaussian_mod (p n k : ℕ) (hp : 1 < p) (hk : k ≤ n) :
    gaussian p n k % p = 1 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simpa [gaussian] using Nat.mod_eq_of_lt hp
  | succ n ih =>
    cases k with
    | zero => simpa [gaussian] using Nat.mod_eq_of_lt hp
    | succ k =>
      rw [gaussian, pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact ih k (by omega)

def hallFactor (p a b c : ℕ) : ℕ :=
  p ^ (c * (a-b)) * gaussian p (a-c) (b-c)

theorem hall_factor_residue (p a b c : ℕ) (hp : 1 < p) (hba : b ≤ a) :
    hallFactor p a b c % p = if c = 0 ∨ a = b then 1 else 0 := by
  have gaussian_one := gaussian_mod p (a-c) (b-c) hp (by omega)
  by_cases h : c = 0 ∨ a = b
  · rw [if_pos h]
    rcases h with rfl | rfl <;> simpa [hallFactor] using gaussian_one
  · rw [if_neg h]
    have pos : 0 < c * (a-b) := Nat.mul_pos (by omega) (by omega)
    cases he : c * (a-b) with
    | zero => omega
    | succ t => simp [hallFactor, he, pow_succ', Nat.mul_assoc]

theorem product_one_mod {ι : Type*} (p : ℕ) (hp : 1 < p) (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i % p = 1) :
    (∏ i ∈ s, f i) % p = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Nat.mod_eq_of_lt hp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Nat.mul_mod, hf i (by simp),
      ih (fun j hj => hf j (by simp [hj])), one_mul, Nat.mod_eq_of_lt hp]

open scoped Classical in
theorem hall_product_residue (p e : ℕ) (a b : ℕ → ℕ) (hp : 1 < p)
    (hab : ∀ j < e, b j ≤ a j) (hend : b e = 0) (hpos : ∀ j < e, 0 < b j) :
    (∏ j ∈ Finset.range e, hallFactor p (a j) (b j) (b (j+1))) % p =
      if ∀ j, j+1 < e → a j = b j then 1 else 0 := by
  classical
  split_ifs with h
  · apply product_one_mod p hp
    intro j hj
    have lt := Finset.mem_range.mp hj
    rw [hall_factor_residue _ _ _ _ hp (hab j lt)]
    by_cases last : j+1 = e
    · simp [last, hend]
    · simp [h j (by omega)]
  · push Not at h
    obtain ⟨j, hj, ne⟩ := h
    have lt : j < e := by omega
    have zero : hallFactor p (a j) (b j) (b (j+1)) % p = 0 := by
      rw [hall_factor_residue _ _ _ _ hp (hab j lt)]
      simp [ne, Nat.ne_of_gt (hpos _ hj)]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero zero).trans
      (Finset.dvd_prod_of_mem (fun i => hallFactor p (a i) (b i) (b (i+1)))
        (Finset.mem_range.mpr lt)))

theorem bounded_block_residue {ι : Type*} (p : ℕ) (s : Finset ι)
    (w : ι → ℤ) (P : ι → Prop) [DecidablePred P] (hn : s.card < p)
    (hw : ∀ i ∈ s, w i ≡ (if P i then 1 else 0) [ZMOD (p : ℤ)]) :
    (∑ i ∈ s, w i) % (p : ℤ) = ((s.filter P).card : ℤ) := by
  classical
  have add_all (t : Finset ι) (h : ∀ i ∈ t, w i ≡ (if P i then 1 else 0) [ZMOD (p : ℤ)]) :
      (∑ i ∈ t, w i) ≡ (∑ i ∈ t, if P i then 1 else 0) [ZMOD (p : ℤ)] := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))
  have same := add_all s hw
  change _ % (p : ℤ) = _ % (p : ℤ) at same
  rw [Finset.sum_boole] at same
  rw [same, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (Finset.card_filter_le s P).trans_lt hn)]

theorem first_harmonic_on_pair {R : Type*} [CommRing R] (z : R) (n : ℕ) (hn : n ≤ 2) :
    z^n - z^(2-n) = ((n : R)-1) * (z^2-1) := by
  interval_cases n <;> norm_num

theorem first_harmonic_sum {R ι : Type*} [CommRing R] (z : R) (s : Finset ι)
    (n : ι → ℕ) (hn : ∀ i ∈ s, n i ≤ 2) :
    ∑ i ∈ s, (z^(n i) - z^(2-n i)) =
      ((∑ i ∈ s, (n i : R)) - (s.card : R)) * (z^2-1) := by
  calc
    _ = ∑ i ∈ s, (((n i : R)-1) * (z^2-1)) :=
      Finset.sum_congr rfl fun i hi => first_harmonic_on_pair z (n i) (hn i hi)
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib]; simp

def repunit (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 1 + p * repunit p r

def firstDigit (p n : ℕ) : ℕ :=
  if n = 0 then 0 else 1 + (n-1) % p

theorem first_digit_at_capacity (p h t : ℕ) (hh : 0 < h) (hc : h ≤ p) :
    firstDigit p (h+p*t) = h := by
  have hn : h+p*t ≠ 0 := by omega
  have rearrange : h+p*t-1 = h-1+p*t := by omega
  simp only [firstDigit, if_neg hn, rearrange, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show h-1 < p by omega)]
  omega

theorem repunit_block_step {ι : Type*} (p : ℕ) (s : Finset ι) (r : ι → ℕ) :
    ∑ i ∈ s, repunit p (r i) =
      (s.filter (fun i => 0 < r i)).card + p * ∑ i ∈ s, repunit p (r i-1) := by
  have step (n : ℕ) : repunit p n = (if 0 < n then 1 else 0) + p * repunit p (n-1) := by
    cases n <;> simp [repunit]
  calc
    _ = ∑ i ∈ s, ((if 0 < r i then 1 else 0) + p * repunit p (r i-1)) :=
      Finset.sum_congr rfl fun i _ => step (r i)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp

theorem block_rank_digit {ι : Type*} (p : ℕ) (s : Finset ι) (r : ι → ℕ)
    (cap : s.card ≤ p) :
    firstDigit p (∑ i ∈ s, repunit p (r i)) = (s.filter (fun i => 0 < r i)).card := by
  classical
  by_cases hz : (s.filter (fun i => 0 < r i)).card = 0
  · have empty := Finset.card_eq_zero.mp hz
    have allzero (i : ι) (hi : i ∈ s) : r i = 0 := by
      by_contra hn
      have inside : i ∈ s.filter (fun j => 0 < r j) :=
        Finset.mem_filter.mpr ⟨hi, by omega⟩
      simp [empty] at inside
    have total : (∑ i ∈ s, repunit p (r i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [allzero i hi, repunit]
    simp [total, firstDigit, hz]
  · rw [repunit_block_step]
    exact first_digit_at_capacity _ _ _ (by omega) ((Finset.card_filter_le ..).trans cap)

theorem block_rank_remainder {ι : Type*} (p : ℕ) (s : Finset ι) (r : ι → ℕ)
    (hp : 0 < p) (cap : s.card ≤ p) :
    ((∑ i ∈ s, repunit p (r i)) - firstDigit p (∑ i ∈ s, repunit p (r i))) / p =
      ∑ i ∈ s, repunit p (r i-1) := by
  rw [block_rank_digit _ _ _ cap, repunit_block_step, Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ hp]

end Syxtek.CohenLenstra.QuotientResidueTests
