import CohenLenstra.RankPartition

/-! # Reading a finite abelian p-group when its order is known -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

/-- At most one row of a partition of n can extend past floor(n/2). -/
theorem unique_long_row {ι : Type*} [Fintype ι] (length : ι → ℕ) (J : ℕ)
    (bound : ∑ i, length i ≤ 2*J+1) {a b : ι}
    (ha : J < length a) (hb : J < length b) : a = b := by
  classical
  by_contra h
  have pair : ({a,b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := length) pair
    (fun i _ _ => Nat.zero_le _)
  simp [h] at le
  omega

/-- Beyond the halfway point the remaining cells form a single row. -/
theorem sum_min_after_half {ι : Type*} [Fintype ι] (length : ι → ℕ) {J j : ℕ}
    (bound : ∑ i, length i ≤ 2*J+1) (hj : J ≤ j) :
    (∑ i, min (length i) j) =
      min (∑ i, length i) ((∑ i, min (length i) J)+(j-J)) := by
  classical
  by_cases anyLong : ∃ i, J < length i
  · obtain ⟨a,ha⟩ := anyLong
    let rest := (Finset.univ : Finset ι).erase a
    have small (i : ι) (hi : i ∈ rest) : length i ≤ J := by
      by_contra! h
      exact (Finset.mem_erase.mp hi).1 (unique_long_row length J bound h ha)
    have after (k : ℕ) (hk : J ≤ k) :
        (∑ i, min (length i) k) = (∑ i ∈ rest, length i) + min (length a) k := by
      rw [← Finset.sum_erase_add Finset.univ (fun i => min (length i) k) (Finset.mem_univ a)]
      exact congrArg (· + min (length a) k)
        (Finset.sum_congr rfl (fun i hi => min_eq_left ((small i hi).trans hk)))
    have total : (∑ i, length i) = (∑ i ∈ rest, length i) + length a :=
      (Finset.sum_erase_add Finset.univ length (Finset.mem_univ a)).symm
    rw [after j hj,after J le_rfl,total]
    omega
  · push Not at anyLong
    have filled (k : ℕ) (hk : J ≤ k) :
        (∑ i, min (length i) k) = ∑ i, length i :=
      Finset.sum_congr rfl (fun i _ => min_eq_left ((anyLong i).trans hk))
    rw [filled j hj,filled J le_rfl]
    omega

private theorem row_product_order (p : ℕ) [Fact p.Prime] {m : ℕ} (e : Fin m → ℕ) :
    Nat.card (RowProduct p e) = p^(∑ i, (e i+1)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  change Nat.card ((i : Fin m) → CyclicRow p (e i)) = _
  rw [Nat.card_pi]
  simp only [CyclicRow,Complex.card_rootsOfUnity,← pow_succ,Finset.prod_pow_eq_pow_sum]

/-- For groups of order p^n, torsion sizes through floor(n/2) identify the group. -/
theorem p_group_iso_iff_half_order_profile (p n : ℕ) [Fact p.Prime]
    (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (pa : IsPGroup p A) (pb : IsPGroup p B)
    (ca : Nat.card A = p^n) (cb : Nat.card B = p^n) :
    Nonempty (A ≃* B) ↔ ∀ j ≤ n/2, torsionProfile p A j = torsionProfile p B j := by
  constructor
  · rintro ⟨equiv⟩ j _
    exact torsion_profile_congr equiv p j
  · intro readings
    obtain ⟨ma,la,_,⟨ea⟩⟩ := exists_ordered_row_product p A pa
    obtain ⟨mb,lb,_,⟨eb⟩⟩ := exists_ordered_row_product p B pb
    have inj : Function.Injective (fun k : ℕ => p^k) :=
      pow_right_injective₀ (Fact.out : p.Prime).pos (Fact.out : p.Prime).ne_one
    have sizeA : (∑ i, (la i+1)) = n := inj
      ((row_product_order p la).symm.trans ((Nat.card_congr ea.toEquiv).symm.trans ca))
    have sizeB : (∑ i, (lb i+1)) = n := inj
      ((row_product_order p lb).symm.trans ((Nat.card_congr eb.toEquiv).symm.trans cb))
    have readingA (j : ℕ) : torsionProfile p A j = p^(∑ i, min (la i+1) j) := by
      rw [torsion_profile_congr ea,profile_row_product,sum_min_row_lengths]
    have readingB (j : ℕ) : torsionProfile p B j = p^(∑ i, min (lb i+1) j) := by
      rw [torsion_profile_congr eb,profile_row_product,sum_min_row_lengths]
    have initial := inj (((readingA (n/2)).symm.trans (readings (n/2) le_rfl)).trans (readingB (n/2)))
    have later (j : ℕ) (hj : n/2 ≤ j) : torsionProfile p A j = torsionProfile p B j := by
      have bound : n ≤ 2*(n/2)+1 := by omega
      rw [readingA,readingB,sum_min_after_half _ (sizeA ▸ bound) hj,
        sum_min_after_half _ (sizeB ▸ bound) hj,sizeA,sizeB,initial]
    apply (p_group_iso_iff_bounded_profile p n A B pa pb (fun b => by
      rw [← cb]
      exact pow_card_eq_one')).mpr
    intro j _
    rcases le_total j (n/2) with h | h
    · exact readings j h
    · exact later j h

end Syxtek.CohenLenstra
