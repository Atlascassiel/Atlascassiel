import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! A partition lists the exponents of the cyclic factors of a finite abelian
p-group in decreasing order, padded by zeros. A quotient exists precisely
when its partition is at most the source partition in every coordinate. -/

namespace Syxtek.CohenLenstra.SplittingPatternQuotients

def corners (g : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun i => i = 0 ∨ g i < g (i - 1))

def raised (g : ℕ → ℕ) (s : Finset ℕ) (i : ℕ) : ℕ :=
  g i + if i ∈ s then 1 else 0

theorem raised_antitone (g : ℕ → ℕ) (hg : Antitone g) (n : ℕ) (s : Finset ℕ)
    (hs : s ⊆ corners g n) : Antitone (raised g s) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i + 1 ∈ s
  · have drop : g (i + 1) < g i := by
      have hc := (Finset.mem_filter.mp (hs hi)).2
      simpa using hc
    calc
      raised g s (i + 1) ≤ g i := by simpa [raised, hi] using drop
      _ ≤ raised g s i := Nat.le_add_right _ _
  · calc
      raised g s (i + 1) = g (i + 1) := by simp [raised, hi]
      _ ≤ g i := hg (Nat.le_succ i)
      _ ≤ raised g s i := Nat.le_add_right _ _

theorem raised_le_iff (g a : ℕ → ℕ) (s : Finset ℕ) :
    raised g s ≤ a ↔ g ≤ a ∧ ∀ i ∈ s, g i < a i := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · exact (Nat.le_add_right _ _).trans (h i)
    · simpa [raised, hi] using h i
  · rintro ⟨h, hs⟩ i
    by_cases hi : i ∈ s
    · simpa [raised, hi] using hs i hi
    · simpa [raised, hi] using h i

theorem eq_of_same_corners {a g : ℕ → ℕ} (ha : Antitone a) (n : ℕ) (hn : g n = 0)
    (h : g ≤ a) (same : ∀ i ∈ corners g n, a i = g i) : a = g := by
  have initial (i : ℕ) : i ≤ n → a i = g i := by
    induction i with
    | zero => exact fun _ => same 0 (by simp [corners])
    | succ i ih =>
      intro hi
      by_cases drop : g (i+1) < g i
      · apply same
        simp [corners, show i + 1 < n + 1 by omega, drop]
      · apply Nat.le_antisymm _ (h _)
        calc
          a (i+1) ≤ a i := ha (Nat.le_succ i)
          _ = g i := ih (by omega)
          _ ≤ g (i+1) := Nat.le_of_not_gt drop
  funext i
  by_cases hi : i ≤ n
  · exact initial i hi
  · apply Nat.le_antisymm _ (h i)
    calc
      a i ≤ a n := ha (show n ≤ i by omega)
      _ = 0 := (initial n le_rfl).trans hn
      _ ≤ g i := Nat.zero_le _

open scoped Classical in
/-- Exact type is a finite alternating sum of ordinary quotient-existence tests. -/
theorem exact_partition_from_quotients (a g : ℕ → ℕ) (ha : Antitone a) (n : ℕ)
    (hn : g n = 0) :
    (∑ s ∈ (corners g n).powerset,
      (if raised g s ≤ a then (-1 : ℤ)^s.card else 0)) =
      (if a = g then 1 else 0) := by
  classical
  by_cases h : g ≤ a
  · let b := (corners g n).filter (fun i => g i < a i)
    have sets : ((corners g n).powerset.filter (fun s => raised g s ≤ a)) = b.powerset := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, raised_le_iff, h, true_and]
      constructor
      · rintro ⟨hs, lt⟩ i hi
        exact Finset.mem_filter.mpr ⟨hs hi, lt i hi⟩
      · intro hs
        exact ⟨fun i hi => (Finset.mem_filter.mp (hs hi)).1,
          fun i hi => (Finset.mem_filter.mp (hs hi)).2⟩
    have empty_iff : b = ∅ ↔ a = g := by
      constructor
      · intro empty
        apply eq_of_same_corners ha n hn h
        intro i hi
        by_contra! ne
        have hb : i ∈ b := Finset.mem_filter.mpr ⟨hi, lt_of_le_of_ne (h i) (Ne.symm ne)⟩
        simp [empty] at hb
      · rintro rfl
        simp [b]
    rw [← Finset.sum_filter, sets, Finset.sum_powerset_neg_one_pow_card]
    simp only [empty_iff]
  · have impossible (s : Finset ℕ) : ¬ raised g s ≤ a :=
      fun hs => h ((raised_le_iff g a s).mp hs).1
    have different : a ≠ g := fun e => h (le_of_eq e.symm)
    simp [impossible, different]

end Syxtek.CohenLenstra.SplittingPatternQuotients
