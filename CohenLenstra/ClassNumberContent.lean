import Mathlib

/-! Finite parts of the class-number divisibility argument. -/

namespace Syxtek.CohenLenstra

open scoped Classical

/-- Two seed coefficients twice coprime class numbers bound the common divisor. -/
theorem class_content_of_two_seeds {g a b : ℕ} (hab : Nat.Coprime a b)
    (ha : g ∣ 2 * a) (hb : g ∣ 2 * b) : g ∣ 2 := by
  have h := Nat.dvd_gcd ha hb
  simpa [Nat.gcd_mul_left, hab.gcd_eq_one] using h

/-- Every odd prime has a witness among class numbers with gcd dividing two. -/
theorem prime_witness_of_class_content {D : Type*} (fields : Finset D) (h : D → ℕ)
    {p : ℕ} (large : 2 < p) (content : fields.gcd h ∣ 2) :
    ∃ d ∈ fields, ¬ p ∣ h d := by
  by_contra! all
  have common : p ∣ fields.gcd h := Finset.dvd_gcd all
  exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) (common.trans content))

/-- If a field serves at most two auxiliary primes, their number gives a
lower bound for the count of actual fields with the required indivisibility. -/
theorem count_prime_witnesses_of_class_content {R D : Type*} [Fintype R] [DecidableEq D]
    (fields : Finset D) (family : R → Finset D) (h : D → ℕ)
    (within : ∀ r, family r ⊆ fields)
    (content : ∀ r, (family r).gcd h ∣ 2)
    (overlap : ∀ d ∈ fields,
      ((Finset.univ : Finset R).filter (fun r => d ∈ family r)).card ≤ 2)
    {p : ℕ} (large : 2 < p) :
    Fintype.card R ≤ (fields.filter (fun d => ¬ p ∣ h d)).card * 2 := by
  classical
  choose witness mem avoids using
    fun r => prime_witness_of_class_content (family r) h large (content r)
  let good := fields.filter fun d => ¬ p ∣ h d
  have maps : ∀ r ∈ (Finset.univ : Finset R), witness r ∈ good :=
    fun r _ => Finset.mem_filter.mpr ⟨within r (mem r), avoids r⟩
  by_contra! short
  obtain ⟨d, hd, many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show good.card * 2 < (Finset.univ : Finset R).card by simpa [good] using short)
  have incl : (Finset.univ.filter fun r => witness r = d) ⊆
      (Finset.univ.filter fun r => d ∈ family r) := by
    intro r hr
    obtain ⟨hr',eq⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hr', eq ▸ mem r⟩
  exact (not_lt_of_ge ((Finset.card_le_card incl).trans
    (overlap d (Finset.mem_filter.mp hd).1))) many

end Syxtek.CohenLenstra
