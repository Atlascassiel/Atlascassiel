import CohenLenstra.RankPartition

/-! A finite abelian group of known order p^k is determined by its torsion
counts through p^(k/2), with natural-number division. At most one cyclic
factor can have a longer exponent. Syxtek (@Atlascassiel), with Codex. -/

namespace Syxtek.CohenLenstra.HalfOrderTorsion

open scoped BigOperators

/-- Past the halfway point the profile increases by one at each layer
until it reaches the full order exponent. -/
theorem clipped_sum {ι : Type*} [Fintype ι] (e : ι → ℕ) {k j : ℕ}
    (total : ∑ i, e i = k) (hj : k / 2 ≤ j) :
    (∑ i, min (e i) j) = min k ((∑ i, min (e i) (k / 2)) + (j - k / 2)) := by
  classical
  by_cases allSmall : ∀ i, e i ≤ k / 2
  · have full (u : ℕ) (hu : k / 2 ≤ u) : (∑ i, min (e i) u) = k := by
      simpa only [min_eq_left ((allSmall _).trans hu)] using total
    rw [full j hj, full _ le_rfl]
    omega
  push Not at allSmall
  obtain ⟨i, hi⟩ := allSmall
  let s := (Finset.univ : Finset ι).erase i
  have split (f : ι → ℕ) : (∑ b ∈ s, f b) + f i = ∑ b, f b :=
    Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have remainder := (split e).trans total
  have small (b : ι) (hb : b ∈ s) : e b ≤ k / 2 := by
    have bound := Finset.single_le_sum (fun a (_ : a ∈ s) => Nat.zero_le (e a)) hb
    omega
  have clipped (u : ℕ) (hu : k / 2 ≤ u) :
      (∑ b, min (e b) u) = (∑ b ∈ s, e b) + min (e i) u := by
    rw [← split (fun b => min (e b) u)]
    exact congrArg (· + min (e i) u)
      (Finset.sum_congr rfl fun b hb => min_eq_left ((small b hb).trans hu))
  rw [clipped j hj, clipped _ le_rfl]
  omega

/-- The cardinality of each higher torsion subgroup is forced by the
cardinality at the halfway point and the full group order. -/
theorem higher_torsion_card (p : ℕ) [Fact p.Prime] {k j : ℕ}
    (A : Type*) [CommGroup A] [Finite A] (ha : IsPGroup p A)
    (orderA : Nat.card A = p^k) (hj : k / 2 ≤ j) :
    torsionProfile p A j =
      p ^ min k ((torsionProfile p A (k / 2)).factorization p + (j - k / 2)) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, e, _, ⟨v⟩⟩ := exists_ordered_row_product p A ha
  have orderRows : Nat.card (RowProduct p e) = p^(∑ i, (e i + 1)) := by
    change Nat.card ((i : Fin m) → rootsOfUnity (p^(e i)*p) ℂ) = _
    rw [Nat.card_pi]
    simp only [Complex.card_rootsOfUnity, ← pow_succ, Finset.prod_pow_eq_pow_sum]
  have orderEq := orderRows.symm.trans ((Nat.card_congr v.toEquiv).symm.trans orderA)
  have total := congrArg (fun n : ℕ => n.factorization p) orderEq
  simp only [Nat.factorization_pow_self (Fact.out : p.Prime)] at total
  have profile (t : ℕ) : torsionProfile p A t = p^(∑ i, min (e i + 1) t) := by
    rw [torsion_profile_congr v, profile_row_product, ← sum_min_row_lengths]
  rw [profile j, profile (k / 2), Nat.factorization_pow_self (Fact.out : p.Prime)]
  exact congrArg (p ^ ·) (clipped_sum (fun i => e i + 1) total hj)

/-- For groups of the same known order, the first floor(k/2) torsion
counts identify the isomorphism type. -/
theorem iso_iff_half_torsion (p : ℕ) [Fact p.Prime] (k : ℕ)
    (A B : Type*) [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (ha : IsPGroup p A) (hb : IsPGroup p B)
    (orderA : Nat.card A = p^k) (orderB : Nat.card B = p^k) :
    Nonempty (A ≃* B) ↔ ∀ j ≤ k / 2, torsionProfile p A j = torsionProfile p B j := by
  constructor
  · rintro ⟨v⟩ j _
    exact torsion_profile_congr v p j
  · intro h
    apply (p_group_iso_iff_bounded_profile p k A B ha hb (fun b => by
      rw [← orderB]; exact pow_card_eq_one')).mpr
    intro j _
    rcases le_total j (k / 2) with hj | hj
    · exact h j hj
    · rw [higher_torsion_card p A ha orderA hj, higher_torsion_card p B hb orderB hj,
        h _ le_rfl]

end Syxtek.CohenLenstra.HalfOrderTorsion
