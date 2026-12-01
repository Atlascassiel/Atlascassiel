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

end Syxtek.CohenLenstra.CubicFourierEnergy
