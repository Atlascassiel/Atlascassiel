import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib

/-! # Rank histories ending in zero on the exact class-group sample -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField Topology

private def powerKernel (A : Type*) [CommGroup A] (p n : ℕ) : Subgroup A :=
  (powMonoidHom (p ^ n) : A →* A).ker

private theorem powerKernel_mono (A : Type*) [CommGroup A] (p n : ℕ) :
    powerKernel A p n ≤ powerKernel A p (n+1) := by
  intro x hx
  change x^(p^n) = 1 at hx
  change x^(p^(n+1)) = 1
  rw [pow_succ, pow_mul, hx, one_pow]

/-- Equality at one pair of successive p-power kernels forces equality at the next pair. -/
theorem stabilized_power_counts (A : Type*) [CommGroup A] [Finite A] (p n : ℕ)
    (same : Nat.card (powerKernel A p n) = Nat.card (powerKernel A p (n+1))) :
    Nat.card (powerKernel A p (n+1)) = Nat.card (powerKernel A p (n+2)) := by
  have first := Subgroup.eq_of_le_of_card_ge (powerKernel_mono A p n) same.ge
  have next : powerKernel A p (n+1) = powerKernel A p (n+2) := by
    apply le_antisymm (powerKernel_mono A p (n+1))
    intro x hx
    have hp : x^p ∈ powerKernel A p (n+1) := by
      change (x^p)^(p^(n+1)) = 1
      change x^(p^(n+2)) = 1 at hx
      simpa only [←pow_mul,←pow_succ'] using hx
    rw [←first] at hp
    change (x^p)^(p^n) = 1 at hp
    change x^(p^(n+1)) = 1
    simpa only [←pow_mul,←pow_succ'] using hp
  exact congrArg (fun K : Subgroup A => Nat.card K) next

private theorem kernel_zero (A : Type*) [CommGroup A] (p : ℕ) :
    Nat.card (powerKernel A p 0) = 1 := by
  have trivial : powerKernel A p 0 = ⊥ := by ext x; simp [powerKernel]
  simp [trivial]

/-- On each finite abelian group, appending another zero preserves a history ending in zero. -/
theorem terminal_history_iff (A : Type*) [CommGroup A] [Finite A] (p : ℕ)
    (h : ℕ → ℕ) (ant : Antitone h) (j : ℕ) (zero : h j = 0) :
    (∀ i < j+2, Nat.card (powMonoidHom (p^(i+1)) : A →* A).ker =
        p^(∑ k ∈ Finset.range (i+1), h k)) ↔
    (∀ i < j+1, Nat.card (powMonoidHom (p^(i+1)) : A →* A).ker =
        p^(∑ k ∈ Finset.range (i+1), h k)) := by
  constructor
  · intro longer i hi
    exact longer i (by omega)
  intro shorter i hi
  by_cases old : i < j+1
  · exact shorter i old
  have last : i = j+1 := by omega
  subst i
  have nextZero : h (j+1) = 0 := by
    exact Nat.le_antisymm ((ant (Nat.le_succ j)).trans zero.le) (Nat.zero_le _)
  have prevCount (n : ℕ) (hn : n ≤ j+1) :
      Nat.card (powerKernel A p n) = p^(∑ k ∈ Finset.range n, h k) := by
    cases n with
    | zero => simp [kernel_zero]
    | succ n => exact shorter n (by omega)
  have equal : Nat.card (powerKernel A p j) = Nat.card (powerKernel A p (j+1)) := by
    rw [prevCount j (by omega),prevCount (j+1) le_rfl,Finset.sum_range_succ,zero,add_zero]
  change Nat.card (powerKernel A p (j+2)) = _
  rw [←stabilized_power_counts A p j equal,prevCount (j+1) le_rfl,Finset.sum_range_succ (n := j+1),
    nextZero,add_zero]

/-- The parent transition at rank zero holds as an identity for every discriminant cutoff. -/
theorem zero_transition_exact (p : ℕ) (h : ℕ → ℕ) (ant : Antitone h)
    (j : ℕ) (zero : h j = 0) :
    let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p:ℝ)^(i+1))
    let E (m : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
      ∀ i < m, Nat.card (powMonoidHom (p^(i+1)) : A →* A).ker =
        p^(∑ k ∈ Finset.range (i+1), h k)
    let f (m X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (E m)).card : ℝ) /
      (imagQuadRadicandsUpTo X).card
    let transition := (η (h j))^2 /
      ((p:ℝ)^(h (j+1)*h (j+1)) * (η (h (j+1)))^2 * η (h j-h (j+1)))
    ∀ X, f (j+2) X - transition*f (j+1) X = 0 := by
  intro η E f transition X
  have nextZero : h (j+1) = 0 := by
    exact Nat.le_antisymm ((ant (Nat.le_succ j)).trans zero.le) (Nat.zero_le _)
  have one : transition = 1 := by simp [transition,zero,nextZero,η]
  have events : E (j+2) = E (j+1) := by
    funext d
    apply propext
    constructor
    · rintro ⟨hs,hn,history⟩
      let : Fact (Squarefree d) := ⟨hs⟩
      let : Fact (d ≠ 1) := ⟨hn⟩
      exact ⟨hs,hn,(terminal_history_iff _ p h ant j zero).mp history⟩
    · rintro ⟨hs,hn,history⟩
      let : Fact (Squarefree d) := ⟨hs⟩
      let : Fact (d ≠ 1) := ⟨hn⟩
      exact ⟨hs,hn,(terminal_history_iff _ p h ant j zero).mpr history⟩
  simp [f,events,one]

end Syxtek.CohenLenstra
