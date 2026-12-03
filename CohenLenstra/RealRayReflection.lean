import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace Syxtek.CohenLenstra.RealRay

/-- A target of exponent strictly below the cutoff detects every cyclic factor. -/
theorem exact_type_from_truncation (k : ℕ) (es ts : List ℕ)
    (bound : ∀ t ∈ ts, t < k) : es.map (min k) = ts ↔ es = ts := by
  induction es generalizing ts with
  | nil => simp
  | cons e es ih =>
    cases ts with
    | nil => simp
    | cons t ts =>
      have ht := bound t (by simp)
      have tail := ih ts (fun u hu => bound u (by simp [hu]))
      simp only [List.map_cons, List.cons.injEq, tail]
      have head : min k e = t ↔ e = t := by omega
      rw [head]

/-- A character that intertwines a generator intertwines every positive power. -/
theorem character_on_powers {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : A → A) (f : A →+ B) (g : ℕ) (h : ∀ a, f (s a) = g • f a)
    (n : ℕ) (a : A) : f (s^[n] a) = g ^ n • f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h, ih, smul_smul, pow_succ']

/-- Normalize two local-symbol rows. The first functional then reads the valuation. -/
theorem normalized_local_row {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (v₁ v₂ : V →ₗ[R] R) (u w : V) (c d : Rˣ)
    (hu₁ : v₁ u = 0) (hu₂ : v₂ u = c) (hw₁ : v₁ w = d) :
    ∃ y, v₁ y = 1 ∧ v₂ y = 0 := by
  refine ⟨(↑(d⁻¹) : R) • (w - (v₂ w * ↑(c⁻¹)) • u), ?_, ?_⟩
  · simp [hu₁, hw₁, smul_eq_mul]
  · simp [hu₂, smul_eq_mul, mul_assoc]

/-- Projection onto a primitive valuation row kills exactly the zero-valuation line. -/
theorem kernel_of_valuation_row {R : Type*} [CommRing R] (c : Rˣ)
    (v w : R) : v * (c : R) + w * 0 = 0 ↔ v = 0 := by
  simp

/-- If an ordinary rank can gain at most one, rank two has only these two sources. -/
theorem second_rank_layer (a r : ℕ) (lo : a ≤ r) (hi : r ≤ a + 1) (bound : r ≤ 2) :
    r = 2 ↔ a = 2 ∨ (a = 1 ∧ a < r) := by omega

/-- The companion involution at level 25 gives scalar 23. The inverse scalar is 13. -/
theorem companion_scalars : (-(2 : ZMod 25) = 23) ∧
    (2 * 13 = (1 : ZMod 25)) ∧ (2 * 23 ≠ (1 : ZMod 25)) := by decide

/-- A finite list of 3-torsion orders bounds the number of trivial groups. -/
theorem classfree_count_bound (xs : List ℕ) (h : ∀ x ∈ xs, x = 1 ∨ 3 ≤ x) :
    3 * xs.length ≤ xs.sum + 2 * xs.count 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    rcases hx with he | he
    · subst x
      simp only [List.length_cons, List.sum_cons, List.count_cons_self]
      omega
    · have hn : x ≠ 1 := by omega
      simp [hn]
      omega

/-- Conditional class-free fractions in the one- and two-prime families. -/
theorem tower_density_weights (a b : ℝ) (ha : 5 / 6 ≤ a) (hb : 1 / 2 ≤ b) :
    19 / 24 ≤ (7 / 8) * a + (1 / 8) * b := by linarith

end Syxtek.CohenLenstra.RealRay
