import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! Finite Fourier identities for the cubic-field multiplicity and its centered spectrum. -/
namespace Syxtek.CohenLenstra.CubicFourierEnergy

open scoped BigOperators ComplexConjugate

variable {N : ℕ} [NeZero N]

theorem dft_pairing (f g : ZMod N → ℂ) :
    ∑ k, ZMod.dft f k * g k = ∑ j, f j * ZMod.dft g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm k j]
  ring

theorem dft_conjugation (f : ZMod N → ℂ) (k : ZMod N) :
    conj (ZMod.dft f k) = ZMod.dft (fun j ↦ conj (f j)) (-k) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, ← AddChar.map_neg_eq_conj,
    mul_neg, neg_neg]

theorem cyclic_parseval (f : ZMod N → ℂ) :
    ∑ k, Complex.normSq (ZMod.dft f k) = (N : ℝ) * ∑ j, Complex.normSq (f j) := by
  have hdual (j : ZMod N) : ZMod.dft (fun k ↦ conj (ZMod.dft f k)) j =
      (N : ℂ) * conj (f j) := by
    calc
      _ = conj (ZMod.dft (ZMod.dft f) (-j)) := by
        simpa only [neg_neg] using (dft_conjugation (ZMod.dft f) (-j)).symm
      _ = _ := by rw [ZMod.dft_dft]; simp [smul_eq_mul]
  have hc : (∑ k, (Complex.normSq (ZMod.dft f k) : ℂ)) =
      (N : ℂ) * ∑ j, (Complex.normSq (f j) : ℂ) := by
    calc
      _ = ∑ k, ZMod.dft f k * conj (ZMod.dft f k) := by simp only [Complex.mul_conj]
      _ = ∑ j, f j * ZMod.dft (fun k ↦ conj (ZMod.dft f k)) j :=
        dft_pairing f (fun k ↦ conj (ZMod.dft f k))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hdual, ← Complex.mul_conj]
        ring
  exact_mod_cast hc

noncomputable def minorPart (major : Finset (ZMod N)) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft.symm (fun k ↦ if k ∈ major then 0 else ZMod.dft f k)

/-- The reconstruction error splits exactly into two disjoint frequency sums. -/
theorem minor_reconstruction_energy (major : Finset (ZMod N)) (f g : ZMod N → ℂ) :
    (N : ℝ) * ∑ j, Complex.normSq (minorPart major f j - (f j - g j)) =
      ∑ k, if k ∈ major then Complex.normSq (ZMod.dft f k - ZMod.dft g k)
        else Complex.normSq (ZMod.dft g k) := by
  calc
    _ = ∑ k, Complex.normSq (ZMod.dft (minorPart major f - (f - g)) k) := by
      simpa only [Pi.sub_apply] using (cyclic_parseval (minorPart major f - (f - g))).symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [map_sub, map_sub]
      simp only [Pi.sub_apply, minorPart, LinearEquiv.apply_symm_apply]
      split_ifs <;> simp [Complex.normSq_eq_norm_sq, norm_sub_rev]

theorem centered_pair_identity (m : ℝ) : (m - 1/2)^2 = m*(m-1)+1/4 := by ring

theorem detects_empty_line_set (m : ℕ) (v : ℝ) (h : |v - ((m : ℝ) - 1/2)| < 1/2) :
    v < 0 ↔ m = 0 := by
  rcases abs_lt.mp h with ⟨hl, hu⟩
  cases m with
  | zero => simpa using (show v < 0 by push_cast at hu; linarith)
  | succ n => simp only [Nat.cast_succ] at hl; simp; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The normalized geometric sum distinguishes the trivial root of unity. -/
theorem cyclic_filter_at_root (L : ℕ) (hL : L ≠ 0) (z : ℂ) (hz : z^L = 1) :
    (∑ j ∈ Finset.range L, z^j) / (L : ℂ) = if z = 1 then 1 else 0 := by
  by_cases h : z = 1
  · simp [h, hL]
  · have prod : (∑ j ∈ Finset.range L, z^j) * (z-1) = 0 := by
      rw [geom_sum_mul, hz, sub_self]
    have vanish := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr h)
    simp [h, vanish]

/-- At a field the shifted, doubled centered count is exactly the 3-torsion size. -/
theorem shifted_line_level (r m k : ℕ) (hm : 2*m+1 = 3^r) :
    (3^k ∣ (2*m+1)) ↔ k ≤ r := by
  rw [hm, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)]

theorem nonfield_misses_level (k : ℕ) (hk : 0 < k) : ¬ (3^k ∣ 2) := by
  intro h
  have three : 3 ∣ (3:ℕ)^k := dvd_pow_self _ (by omega)
  exact (by decide : ¬ (3:ℕ) ∣ 2) (three.trans h)

/-- The second moment of the Fejér frequencies gives a curvature bound uniform in L. -/
theorem fejer_frequency_spread (L : ℕ) :
    6 * (∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, ((a : ℝ) - b)^2) =
      (L : ℝ)^2 * ((L : ℝ)^2-1) := by
  have linear (n : ℕ) : (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ)*(n-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have square (n : ℕ) : (∑ j ∈ Finset.range n, (j : ℝ)^2) = (n : ℝ)*(n-1)*(2*n-1)/6 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have expand (a b : ℕ) : ((a : ℝ)-b)^2 = (a : ℝ)^2 + (b : ℝ)^2 - (2*(a : ℝ))*b := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, square, linear]
  ring

theorem ordered_pair_increment (a : ℝ) :
    ((3*a-1)/2)*((3*a-3)/2)-((a-1)/2)*((a-3)/2) = 2*a*(a-1) := by ring

end Syxtek.CohenLenstra.CubicFourierEnergy
