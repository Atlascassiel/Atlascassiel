import CohenLenstra.RankPartition

/-! # Products and sums over the rows and columns of a group partition -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

theorem row_rank_le {m : ℕ} (e : Fin m → ℕ) (j : ℕ) : rowRank e j ≤ m := by
  simpa [rowRank] using (Finset.card_le_univ (Finset.univ.filter fun i => j ≤ e i))

theorem row_at_least_iff {m : ℕ} (e : Fin m → ℕ) (he : Antitone e) (j : ℕ) (i : Fin m) :
    j ≤ e i ↔ (i : ℕ) < rowRank e j := by
  constructor
  · intro hi
    have incl : Finset.Iic i ⊆ Finset.univ.filter (fun a => j ≤ e a) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans (he (Finset.mem_Iic.mp ha))⟩
    simpa [rowRank,Fin.card_Iic] using Finset.card_le_card incl
  · intro hi
    by_contra! h
    have incl : Finset.univ.filter (fun a => j ≤ e a) ⊆ Finset.Iio i := by
      intro a ha
      apply Finset.mem_Iio.mpr
      by_contra! hai
      exact (Nat.not_le_of_lt h) ((Finset.mem_filter.mp ha).2.trans (he hai))
    have contra : rowRank e j ≤ (i : ℕ) := by simpa [rowRank,Fin.card_Iio] using Finset.card_le_card incl
    omega

theorem row_at_eq_iff {m : ℕ} (e : Fin m → ℕ) (he : Antitone e) (j : ℕ) (i : Fin m) :
    e i = j ↔ rowRank e (j+1) ≤ (i : ℕ) ∧ (i : ℕ) < rowRank e j := by
  have a := row_at_least_iff e he j i
  have b := row_at_least_iff e he (j+1) i
  omega

theorem partition_fiber_product {M : Type*} [CommMonoid M] {m k : ℕ} (e : Fin m → ℕ)
    (he : Antitone e) (hlt : ∀ i, e i < k) (v : ℕ → M) :
    (∏ i, v (rowRank e (e i) - (i : ℕ))) =
      ∏ j ∈ Finset.range k, ∏ t ∈ Finset.range (rowRank e j-rowRank e (j+1)), v (t+1) := by
  classical
  let h := rowRank e
  have bounds (j : ℕ) (i : Fin m) (hi : i ∈ Finset.univ.filter fun a => e a = j) :
      h (j+1) ≤ (i : ℕ) ∧ (i : ℕ) < h j := (row_at_eq_iff e he j i).mp (Finset.mem_filter.mp hi).2
  have fiber (j : ℕ) :
      (∏ i ∈ Finset.univ.filter (fun a => e a = j), v (h (e i)-(i : ℕ))) =
      ∏ t ∈ Finset.range (h j-h (j+1)), v (t+1) := by
    apply Finset.prod_bij (fun (i : Fin m) _ => h j - (i : ℕ) - 1)
    · intro i hi
      have hb := bounds j i hi
      apply Finset.mem_range.mpr
      omega
    · intro a ha b hb hab
      have ba := bounds j a ha
      have bb := bounds j b hb
      apply Fin.ext
      omega
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      have hm : h j ≤ m := row_rank_le e j
      let i : Fin m := ⟨h j-t-1,by omega⟩
      have eqi : e i = j := (row_at_eq_iff e he j i).mpr (by
        change h (j+1) ≤ h j-t-1 ∧ h j-t-1 < h j
        omega)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eqi⟩,by dsimp [i]; omega⟩
    · intro i hi
      have hb := bounds j i hi
      rw [(Finset.mem_filter.mp hi).2]
      congr 1
      omega
  have mem (i : Fin m) (_ : i ∈ Finset.univ) : e i ∈ Finset.range k := Finset.mem_range.mpr (hlt i)
  calc
    _ = ∏ j ∈ Finset.range k, ∏ i ∈ Finset.univ.filter (fun a => e a = j), v (h (e i)-(i : ℕ)) :=
      (Finset.prod_fiberwise_of_maps_to mem (fun i => v (h (e i)-(i : ℕ)))).symm
    _ = _ := Finset.prod_congr rfl (fun j _ => fiber j)

theorem partition_column_squares {m k : ℕ} (e : Fin m → ℕ) (hlt : ∀ i, e i < k) :
    (∑ i, ∑ t ∈ Finset.range (e i+1), rowRank e t) =
      ∑ t ∈ Finset.range k, rowRank e t * rowRank e t := by
  let h := rowRank e
  have row (i : Fin m) :
      (∑ t ∈ Finset.range (e i+1), h t) = ∑ t ∈ Finset.range k, if t ≤ e i then h t else 0 := by
    calc
      _ = ∑ t ∈ Finset.range (e i+1), if t ≤ e i then h t else 0 :=
        Finset.sum_congr rfl fun t ht => (if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).symm
      _ = _ := Finset.sum_subset (fun _ ht => Finset.mem_range.mpr ((Finset.mem_range.mp ht).trans_le (hlt i))) (fun t _ hnot => by
        have hn : ¬ t ≤ e i := fun hh => hnot (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hh))
        simp [hn])
  change (∑ i, ∑ t ∈ Finset.range (e i+1), h t) = _
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp [h,rowRank]

end Syxtek.CohenLenstra
