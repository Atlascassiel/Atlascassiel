import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib.Tactic

/-! # The zero-rank case of the quadratic-field transition at every cutoff -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped Classical NumberField BigOperators Topology

private abbrev powerKernel (p k : ℕ) (A : Type*) [CommGroup A] :=
  (powMonoidHom (p^k) : A →* A).ker

private theorem adjacent_kernel_le (p k : ℕ) (A : Type*) [CommGroup A] :
    powerKernel p k A ≤ powerKernel p (k+1) A := by
  intro x hx
  change x^(p^(k+1)) = 1
  rw [pow_succ, pow_mul, show x^(p^k) = 1 from hx, one_pow]

theorem stable_power_kernel_next (p k : ℕ) (A : Type*) [CommGroup A] [Finite A]
    (stable : Nat.card (powerKernel p k A) = Nat.card (powerKernel p (k+1) A)) :
    Nat.card (powerKernel p (k+1) A) = Nat.card (powerKernel p (k+2) A) := by
  have eq := Subgroup.eq_of_le_of_card_ge (adjacent_kernel_le p k A) stable.ge
  have next : powerKernel p (k+1) A = powerKernel p (k+2) A := by
    apply le_antisymm (adjacent_kernel_le p (k+1) A)
    intro x hx
    have hx' : x^p ∈ powerKernel p (k+1) A := by
      change (x^p)^(p^(k+1)) = 1
      rw [← pow_mul, ← pow_succ']
      exact hx
    rw [← eq] at hx'
    change x^(p^(k+1)) = 1
    rw [pow_succ', pow_mul]
    exact hx'
  rw [next]

def hasPowerHistory (p : ℕ) (h : ℕ → ℕ) (m : ℕ) (A : Type*) [CommGroup A] : Prop :=
  ∀ i < m, Nat.card (powMonoidHom (p^(i+1)) : A →* A).ker = p^(∑ t ∈ Finset.range (i+1), h t)

theorem zero_rank_history_iff (p : ℕ) (h : ℕ → ℕ) (j : ℕ) (hz : h j = 0) (hz' : h (j+1) = 0)
    (A : Type*) [CommGroup A] [Finite A] :
    hasPowerHistory p h (j+2) A ↔ hasPowerHistory p h (j+1) A := by
  constructor
  · intro longer i hi
    exact longer i (by omega)
  · intro before i hi
    by_cases old : i < j+1
    · exact before i old
    have last : i = j+1 := by omega
    subst i
    have prev : Nat.card (powerKernel p j A) = p^(∑ t ∈ Finset.range j, h t) := by
      cases j with
      | zero =>
        have trivial : powerKernel p 0 A = ⊥ := by ext x; simp [powerKernel]
        simp [trivial]
      | succ l => exact before l (by omega)
    have at_j := before j (by omega)
    have stable : Nat.card (powerKernel p j A) = Nat.card (powerKernel p (j+1) A) := by
      rw [prev, at_j, Finset.sum_range_succ, hz, add_zero]
    have step := stable_power_kernel_next p j A stable
    calc
      _ = Nat.card (powerKernel p (j+1) A) := step.symm
      _ = _ := by rw [at_j, Finset.sum_range_succ (f := h) (j+1), hz', add_zero]

def fieldPowerHistory (p : ℕ) (h : ℕ → ℕ) (m : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    hasPowerHistory p h m (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))

theorem zero_rank_field_counts (p : ℕ) (h : ℕ → ℕ) (anti : Antitone h) (j : ℕ)
    (hz : h j = 0) (X : ℕ) :
    ((imagQuadRadicandsUpTo X).filter (fieldPowerHistory p h (j+2))).card =
    ((imagQuadRadicandsUpTo X).filter (fieldPowerHistory p h (j+1))).card := by
  classical
  have hz' : h (j+1) = 0 := Nat.eq_zero_of_le_zero ((anti (Nat.le_succ j)).trans hz.le)
  suffices pred : ∀ d, fieldPowerHistory p h (j+2) d ↔ fieldPowerHistory p h (j+1) d by
    simp_rw [propext (pred _)]
  intro d
  unfold fieldPowerHistory
  apply exists_congr
  intro hs
  apply exists_congr
  intro hn
  let _ : Fact (Squarefree d) := ⟨hs⟩
  let _ : Fact (d ≠ 1) := ⟨hn⟩
  exact zero_rank_history_iff p h j hz hz' _

theorem zero_rank_field_transition (p : ℕ) (h : ℕ → ℕ) (anti : Antitone h) (j : ℕ)
    (hz : h j = 0) :
    let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p : ℝ)^(i+1))
    let f (m X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (fieldPowerHistory p h m)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card
    let transition := (η (h j))^2 / ((p : ℝ)^(h (j+1)*h (j+1)) * (η (h (j+1)))^2 * η (h j-h (j+1)))
    Tendsto (fun X => f (j+2) X - transition * f (j+1) X) atTop (𝓝 0) := by
  have hz' : h (j+1) = 0 := Nat.eq_zero_of_le_zero ((anti (Nat.le_succ j)).trans hz.le)
  simp [hz, hz', zero_rank_field_counts p h anti j hz]

end Syxtek.CohenLenstra
