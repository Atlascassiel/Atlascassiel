import Mathlib.Tactic

/-! # Exact tests on a finite set of reciprocal torsion sizes -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

noncomputable def reciprocalNodeWeight (s : Finset ℕ) (node : ℕ → ℝ) (a : ℕ) (u : ℝ) : ℝ :=
  u / node a * ∏ k ∈ s.erase a, (u - node k) / (node a - node k)

theorem reciprocalNodeWeight_self (s : Finset ℕ) {node : ℕ → ℝ}
    (hinj : Function.Injective node) (a : ℕ) (ha : node a ≠ 0) :
    reciprocalNodeWeight s node a (node a) = 1 := by
  unfold reciprocalNodeWeight
  rw [div_self ha, one_mul]
  apply Finset.prod_eq_one
  intro k hk
  apply div_self
  exact sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hk).1 (hinj heq).symm)

theorem reciprocalNodeWeight_other (s : Finset ℕ) (node : ℕ → ℝ)
    {a b : ℕ} (hb : b ∈ s) (hne : b ≠ a) :
    reciprocalNodeWeight s node a (node b) = 0 := by
  unfold reciprocalNodeWeight
  have hz : (∏ k ∈ s.erase a, (node b - node k) / (node a - node k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,hb⟩) (by simp)
  rw [hz,mul_zero]

theorem profile_product_at_mismatch {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ j ∈ s, 0 ≤ f j) (h1 : ∀ j ∈ s, f j ≤ 1)
    {i : ι} (hi : i ∈ s) {c : ℝ} (hc : f i ≤ c) :
    ∏ j ∈ s, f j ≤ c := by
  classical
  have hrest : (∏ j ∈ s.erase i, f j) ≤ ∏ _j ∈ s.erase i, (1 : ℝ) :=
    Finset.prod_le_prod (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj))
  simp only [Finset.prod_const_one] at hrest
  rw [← Finset.mul_prod_erase s f hi]
  exact (mul_le_of_le_one_right (h0 i hi) hrest).trans hc

end Syxtek.CohenLenstra
