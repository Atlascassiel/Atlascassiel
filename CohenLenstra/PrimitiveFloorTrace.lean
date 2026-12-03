import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Floor sums of primitive Dirichlet characters

Dilation of a finite test function against a primitive Dirichlet character
acts by the inverse character, even when the multiplier is a nonunit. The
representative function then gives an exact formula for its floor sum.
-/

namespace CohenLenstraWork.PrimitiveFloorTrace

open scoped BigOperators

variable {q : ℕ} [NeZero q]

private theorem transpose_dft (χ : DirichletCharacter ℂ q)
    (g : ZMod q → ℂ) (t : ZMod q) :
    (∑ a, χ a * ZMod.dft g (t * a)) =
      ∑ k, g k * ZMod.dft (fun a ↦ χ a) (k * t) := by
  classical
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  rw [show k * (t * a) = a * (k * t) by ring]
  ring

/-- Multiplication of the argument of any test function by `t` scales its
pairing with the primitive character by the inverse character at `t`. -/
theorem primitive_sum_dilate (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (f : ZMod q → ℂ) (t : ZMod q) :
    (∑ a, χ a * f (t * a)) = χ⁻¹ t * ∑ a, χ a * f a := by
  classical
  obtain ⟨g, rfl⟩ := (ZMod.dft (N := q) (E := ℂ)).surjective f
  have one := transpose_dft χ g 1
  simp only [one_mul, mul_one] at one
  rw [transpose_dft, one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hχ.fourierTransform_eq_inv_mul_gaussSum (k * t),
    hχ.fourierTransform_eq_inv_mul_gaussSum k, ← neg_mul, map_mul]
  ring

/-- The weighted floor sum is determined by the ordinary first moment of
the character. The multiplier may share prime factors with the conductor. -/
theorem primitive_floor_trace (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℕ) :
    (q : ℂ) * (∑ a : ZMod q, χ a * ((t * a.val / q : ℕ) : ℂ)) =
      ((t : ℂ) - χ⁻¹ (t : ZMod q)) * ∑ a : ZMod q, χ a * (a.val : ℂ) := by
  classical
  have split (a : ZMod q) :
      (q : ℂ) * ((t * a.val / q : ℕ) : ℂ) =
        (t : ℂ) * (a.val : ℂ) - (((t : ZMod q) * a).val : ℂ) := by
    have hv : ((t : ZMod q) * a).val = (t * a.val) % q := by
      calc
        _ = ((↑(t * a.val) : ZMod q)).val := by simp
        _ = _ := ZMod.val_natCast _ _
    rw [hv, eq_sub_iff_add_eq]
    exact_mod_cast (Nat.add_comm _ _).trans (Nat.mod_add_div (t * a.val) q)
  calc
    _ = ∑ a : ZMod q, χ a * ((q : ℂ) * ((t * a.val / q : ℕ) : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ a : ZMod q,
        ((t : ℂ) * (χ a * (a.val : ℂ)) - χ a * (((t : ZMod q) * a).val : ℂ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [split]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        primitive_sum_dilate χ hχ (fun x ↦ (x.val : ℂ)) (t : ZMod q)]
      ring

/-- Shifting the first moment of a periodic mean-zero function gives an
unweighted interval sum. This removes the conductor in the ramified case. -/
theorem weighted_shift_interval (q : ℕ) (f : ℕ → ℤ)
    (period : ∀ n, f (n + q) = f n) (mean : ∑ i ∈ Finset.range q, f i = 0)
    (s len : ℕ) :
    (∑ i ∈ Finset.range q, (i : ℤ) * f (i + (s + len))) -
      (∑ i ∈ Finset.range q, (i : ℤ) * f (i + s)) =
      (q : ℤ) * ∑ i ∈ Finset.range len, f (s + i) := by
  have zero_shift (a : ℕ) : ∑ i ∈ Finset.range q, f (i + a) = 0 := by
    induction a with
    | zero => simpa using mean
    | succ a ih =>
      have h := Finset.sum_range_sub (fun i ↦ f (i + a)) q
      simp only [Finset.sum_sub_distrib, Nat.zero_add, Nat.add_comm q a, period,
        sub_self, ih, sub_zero] at h
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  let W (a : ℕ) : ℤ := ∑ i ∈ Finset.range q, (i : ℤ) * f (i + a)
  have step (a : ℕ) : W (a + 1) - W a = (q : ℤ) * f a := by
    have expand (i : ℕ) :
        (↑(i + 1) : ℤ) * f (i + 1 + a) - (i : ℤ) * f (i + a) =
          ((i : ℤ) * f (i + (a + 1)) - (i : ℤ) * f (i + a)) + f (i + (a + 1)) := by
      rw [show i + 1 + a = i + (a + 1) by omega, Nat.cast_add, Nat.cast_one]
      ring
    have h := Finset.sum_range_sub (fun i ↦ (i : ℤ) * f (i + a)) q
    simpa only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, zero_shift,
      add_zero, Nat.zero_add, Nat.cast_zero, zero_mul, sub_zero, Nat.add_comm q a, period] using h
  have totals := Finset.sum_range_sub (fun i ↦ W (s + i)) len
  change W (s + len) - W s = _
  simpa only [← Nat.add_assoc, Nat.add_zero, step, ← Finset.mul_sum] using totals.symm

end CohenLenstraWork.PrimitiveFloorTrace
