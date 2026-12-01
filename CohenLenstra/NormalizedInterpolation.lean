import CohenLenstra.FixedOrderInterpolation
import CohenLenstra.LatticeCyclicNormalization

/-! Compute the model means of the finite interpolation coefficients by
averaging the proved group identity over free integer lattices. -/

namespace Syxtek.CohenLenstra.NormalizedInterpolation

open IndexedLatticeFlags LatticeCyclicNormalization
open scoped BigOperators Classical

private theorem labelled_copies (A G : Type) [CommGroup A] [Finite A] [CommGroup G] [Finite G]
    (size : Nat.card A = Nat.card G) :
    (Nat.card (Epi A G) : ℝ) = (Nat.card (G ≃* G) : ℝ) *
      (if Nonempty (A ≃* G) then 1 else 0) := by
  let toIso : Epi A G ≃ (A ≃* G) :=
    { toFun := fun f => MulEquiv.ofBijective f.val (f.property.bijective_of_nat_card_le size.le)
      invFun := fun f => ⟨f.toMonoidHom, f.surjective⟩
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => MulEquiv.ext fun _ => rfl }
  rw [Nat.card_congr toIso]
  split_ifs with h
  · obtain ⟨e⟩ := h
    let eqv : (A ≃* G) ≃ (G ≃* G) :=
      { toFun := fun f => e.symm.trans f, invFun := fun f => e.trans f
        left_inv := fun f => MulEquiv.ext fun x => by simp
        right_inv := fun f => MulEquiv.ext fun x => by simp }
    rw [Nat.card_congr eqv, mul_one]
  · let : IsEmpty (A ≃* G) := ⟨fun e => h ⟨e⟩⟩
    simp [Nat.card_of_isEmpty]

private theorem maps_read_sylow (p k : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (orderG : Nat.card G = p^k)
    (A : CommGrpCat.{0}) [Finite A] (valuation : (Nat.card A).factorization p = k) :
    (Nat.card (Epi A G) : ℝ) = (Nat.card (G ≃* G) : ℝ) *
      (if ∃ P : Sylow p A, Nonempty (P ≃* G) then 1 else 0) := by
  let P : Sylow p A := Classical.choice inferInstance
  let : Unique (Sylow p A) := P.unique_of_normal (by infer_instance)
  have cardP : Nat.card P = Nat.card G := by rw [P.card_eq_multiplicity, valuation, orderG]
  have eq : (∃ Q : Sylow p A, Nonempty (Q ≃* G)) ↔ Nonempty (P ≃* G) := by
    constructor
    · rintro ⟨Q,h⟩
      rwa [Subsingleton.elim Q P] at h
    · exact fun h => ⟨P,h⟩
  have restriction := card_surjections_sylow p P hg
  change Nat.card (Epi A G) = Nat.card (Epi P G) at restriction
  rw [restriction, labelled_copies P G cardP]
  by_cases h : Nonempty (P ≃* G)
  · rw [if_pos h, if_pos (eq.mpr h)]
  · rw [if_neg h, if_neg (fun x => h (eq.mp x))]

/-- The full finite interpolation and model-normalization hypothesis of the
proper-quotient reduction, valid at every positive order and every prime. -/
theorem normalized_interpolation (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (G : Type) [CommGroup G] [Finite G] (hg : IsPGroup p G) (orderG : Nat.card G = p^k) :
    let scale (j : ℕ) : ℝ := ∏ t ∈ Finset.range j, ((p : ℝ)-((p : ℝ)⁻¹)^t)
    ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (b : Fin n → ℕ) (a : Fin n → ℝ),
      (∀ i, Finite (B i) ∧ IsPGroup p (B i) ∧ Nat.card (B i) = p^(b i) ∧ b i < k) ∧
      (∑ i, a i*(scale k/scale (k-b i))) = scale k/Nat.card (G ≃* G) ∧
      ∀ (A : CommGrpCat.{0}), Finite A → (Nat.card A).factorization p = k →
        (if ∃ P : Sylow p A, Nonempty (P ≃* G) then (1 : ℝ) else 0) =
          ∑ i, a i * (Nat.card (Epi A (B i)) : ℝ) := by
  dsimp only
  obtain ⟨m,B,b,a,targets,tests⟩ :=
    FixedOrderInterpolation.proper_quotient_interpolation p k hk G hg orderG
  refine ⟨m,B,b,a,fun i => ⟨(targets i).1,(targets i).2.1,(targets i).2.2.1,(targets i).2.2.2.1⟩,
    ?_,tests⟩
  let (i : Fin m) : Finite (B i) := (targets i).1
  let u : ℝ := Nat.card (G ≃* G)
  let : Finite (G ≃* G) :=
    Finite.of_injective (fun e : G ≃* G => (e : G → G)) DFunLike.coe_injective
  have up : 0 < u := by
    dsimp only [u]
    exact_mod_cast (Nat.card_pos (α := G ≃* G))
  let read (T : Type) [CommGroup T] (n : ℕ) (L : QuotientSlice n p k) : ℝ :=
    Nat.card (Epi (LatticeQuotient L) T)
  have linear (n : ℕ) : average n p k (read G n) =
      ∑ i, (u*a i)*average n p k (read (B i) n) := by
    let : Fintype (QuotientSlice n p k) := sliceFintype n p k
    have row (L : QuotientSlice n p k) : read G n L =
        ∑ i, (u*a i)*read (B i) n L := by
      let A := CommGrpCat.of (LatticeQuotient L)
      let : Finite A := finite_quotient L
      have order : Nat.card A = p^k := L.property
      have v : (Nat.card A).factorization p = k := by
        rw [order, Nat.factorization_pow_self (Fact.out : p.Prime)]
      have identity := maps_read_sylow p k G hg orderG A v
      rw [tests A inferInstance v, Finset.mul_sum] at identity
      simpa only [read, u, mul_assoc] using identity
    unfold average
    simp_rw [row]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, mul_div_assoc]
  have predict (i : Fin m) := lattice_quotient_moment p k (b i) (B i)
    (targets i).2.2.1 (targets i).2.2.2.1.le
  have lim := tendsto_finsetSum Finset.univ fun i _ => (predict i).const_mul (u*a i)
  have evaluated := lim.congr' (Filter.Eventually.of_forall fun n => (linear n).symm)
  have target := lattice_quotient_moment p k k G orderG le_rfl
  have eq := tendsto_nhds_unique target evaluated
  have base : modelMass p (k-k) = 1 := by simp [modelMass]
  rw [base] at eq
  have total : (∑ i, a i * modelMass p (k-b i)) = 1/u := by
    apply (eq_div_iff up.ne').mpr
    rw [mul_comm, Finset.mul_sum]
    simpa only [mul_assoc] using eq.symm
  let scale (j : ℕ) : ℝ := ∏ t ∈ Finset.range j, ((p : ℝ)-((p : ℝ)⁻¹)^t)
  change (∑ i, a i * (scale k / scale (k-b i))) = scale k/u
  calc
    _ = scale k * (∑ i, a i * modelMass p (k-b i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change a i * (scale k / scale (k-b i)) = scale k * (a i * (scale (k-b i))⁻¹)
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [total]; ring

end Syxtek.CohenLenstra.NormalizedInterpolation
