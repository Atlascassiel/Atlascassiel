import CohenLenstra.IndexedLatticeFlags
import CohenLenstra.CyclicPowers
import Mathlib

/-! Count sublattices by marking only cyclic quotients. Every character of
a finite abelian p-group has one cyclic image. This removes the need to
classify the intermediate lattices in Hermite normal form. -/

namespace Syxtek.CohenLenstra.LatticeCyclicNormalization

open IndexedLatticeFlags
open scoped BigOperators Classical

/-- At fixed p-power order, every positive cyclic layer together counts
all nontrivial characters of the finite abelian group. -/
theorem cyclic_layers (p k : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] [Finite A]
    (orderA : Nat.card A = p^k) :
    1 + ∑ j ∈ Finset.range k, Nat.card (Epi A (rootsOfUnity (p^(j+1)) ℂ)) = p^k := by
  let layer (j : ℕ) := (powMonoidHom (p^j) : A →* A).ker
  have increasing (j : ℕ) : layer j ≤ layer (j+1) := by
    intro x hx
    change x^(p^(j+1)) = 1
    rw [pow_succ, pow_mul, show x^(p^j) = 1 from hx, one_pow]
  have sum (v : ℕ) :
      1 + ∑ j ∈ Finset.range v, Nat.card (Epi A (rootsOfUnity (p^(j+1)) ℂ)) =
        Nat.card (layer v) := by
    induction v with
    | zero =>
      have first : layer 0 = ⊥ := by ext x; simp [layer, MonoidHom.mem_ker]
      simp [first]
    | succ v ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ih, Epi, card_surjections_cyclic_prime_power]
      have bound := Subgroup.card_le_of_le (increasing v)
      change Nat.card (layer v) + (Nat.card (layer (v+1)) - Nat.card (layer v)) =
        Nat.card (layer (v+1))
      omega
  have last : layer k = ⊤ := by
    apply top_unique
    intro x _
    change x^(p^k) = 1
    rw [← orderA, pow_card_eq_one']
  rw [sum, last, ← orderA]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- For a finitely generated abelian group there are finitely many
subgroups of each positive index. -/
theorem finite_at_index (F : Type*) [CommGroup F] [Group.FG F] (d : ℕ) (hd : d ≠ 0) :
    Finite (AtIndex F d) := by
  let K := (powMonoidHom d : F →* F).range
  let : K.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg F hd
  let : Finite (Subgroup (F ⧸ K)) :=
    Finite.of_injective (fun H : Subgroup (F ⧸ K) => (H : Set (F ⧸ K))) SetLike.coe_injective
  let q := QuotientGroup.mk' K
  have below (L : AtIndex F d) : q.ker ≤ L.val := by
    rw [QuotientGroup.ker_mk']
    rintro _ ⟨x,rfl⟩
    change x^d ∈ L.val
    simpa only [L.property] using L.val.pow_index_mem x
  have recover (L : AtIndex F d) : (L.val.map q).comap q = L.val := by
    rw [Subgroup.comap_map_eq, sup_eq_left.mpr (below L)]
  apply Finite.of_injective (fun L : AtIndex F d => L.val.map q)
  intro L M same
  exact Subtype.ext ((recover L).symm.trans ((congrArg (Subgroup.comap q) same).trans (recover M)))

/-- A homomorphism out of the free lattice is a tuple of arbitrary images. -/
noncomputable def lattice_homs (n : ℕ) (B : Type*) [CommGroup B] :
    (Multiplicative (Fin n → ℤ) →* B) ≃ (Fin n → B) := by
  let V := Fin n → ℤ
  let lin : (Multiplicative V →* B) ≃ (V →ₗ[ℤ] Additive B) :=
    { toFun := fun f => f.toAdditive.toIntLinearMap
      invFun := fun g => g.toAddMonoidHom.toMultiplicative
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact lin.trans ((Pi.basisFun ℤ (Fin n)).constr ℤ (M' := Additive B)).toEquiv.symm

/-- The tuple records the actual images of the integer basis vectors. -/
theorem lattice_homs_apply (n : ℕ) (B : Type*) [CommGroup B]
    (f : Multiplicative (Fin n → ℤ) →* B) (i : Fin n) :
    lattice_homs n B f i = f (Multiplicative.ofAdd (Pi.basisFun ℤ (Fin n) i)) := rfl

private abbrev FreeLattice (n : ℕ) := Multiplicative (Fin n → ℤ)

private theorem finite_homs (n : ℕ) (B : Type*) [CommGroup B] [Finite B] :
    Finite (FreeLattice n →* B) :=
  Finite.of_equiv (Fin n → B) (lattice_homs n B).symm

/-- A nonsurjective tuple of basis images omits some element of the target.
Counting all possible omitted elements bounds the number of such maps. -/
theorem missed_image_bound (n : ℕ) (B : Type*) [CommGroup B] [Finite B] :
    Nat.card {f : FreeLattice n →* B // ¬ Function.Surjective f} ≤
      Nat.card B * (Nat.card B-1)^n := by
  classical
  let : Fintype B := Fintype.ofFinite _
  let bad := {f : FreeLattice n →* B // ¬ Function.Surjective f}
  have omitted (f : bad) : ∃ b : B, ∀ x, f.val x ≠ b := by
    by_contra! h
    exact f.property h
  let encode (f : bad) : Σ b : B, Fin n → {x : B // x ≠ b} :=
    ⟨(omitted f).choose, fun i => ⟨lattice_homs n B f.val i,
      (omitted f).choose_spec (Multiplicative.ofAdd (Pi.basisFun ℤ (Fin n) i))⟩⟩
  have one_to_one : Function.Injective encode := by
    intro f g eq
    apply Subtype.ext
    apply (lattice_homs n B).injective
    exact congrArg (fun t : Σ b : B, Fin n → {x : B // x ≠ b} => fun i => (t.snd i).val) eq
  have remove (b : B) : Nat.card {x : B // x ≠ b} = Nat.card B-1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  calc
    _ ≤ Nat.card (Σ b : B, Fin n → {x : B // x ≠ b}) := Nat.card_le_card_of_injective encode one_to_one
    _ = _ := by
      rw [Nat.card_sigma]
      simp only [Nat.card_fun, Nat.card_fin, remove, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card (α := B), Nat.cast_id]

/-- For a fixed finite abelian target, the fraction of epimorphisms
among all maps from the free rank-n lattice tends to one. -/
theorem generating_limit (B : Type*) [CommGroup B] [Finite B] :
    Filter.Tendsto (fun n : ℕ => (Nat.card (Epi (FreeLattice n) B) : ℝ) / (Nat.card B : ℝ)^n)
      Filter.atTop (nhds 1) := by
  classical
  let m := Nat.card B
  have mp : 0 < m := Nat.card_pos
  have mreal : 0 < (m : ℝ) := by exact_mod_cast mp
  let bad (n : ℕ) := Nat.card {f : FreeLattice n →* B // ¬ Function.Surjective f}
  have total (n : ℕ) : Nat.card (Epi (FreeLattice n) B) + bad n = m^n := by
    let : Finite (FreeLattice n →* B) := finite_homs n B
    let : Fintype (FreeLattice n →* B) := Fintype.ofFinite _
    have allmaps : Nat.card (FreeLattice n →* B) = m^n := by
      rw [Nat.card_congr (lattice_homs n B), Nat.card_fun, Nat.card_fin]
    rw [← allmaps]
    simp only [Epi, bad, Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl]
    have le := Fintype.card_subtype_le (fun f : FreeLattice n →* B => Function.Surjective f)
    omega
  let q : ℝ := ((m-1 : ℕ) : ℝ) / m
  have low : 0 ≤ q := by dsimp [q]; positivity
  have small : q < 1 := by
    dsimp [q]
    apply (div_lt_one mreal).mpr
    exact_mod_cast (show m-1 < m by omega)
  have power := (tendsto_pow_atTop_nhds_zero_of_lt_one low small).const_mul (m : ℝ)
  have zero : Filter.Tendsto (fun n : ℕ => (bad n : ℝ)/(m : ℝ)^n) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun _ => by positivity) (fun n => ?_) (by simpa using power)
    have le : (bad n : ℝ) ≤ m * ((m-1 : ℕ) : ℝ)^n := by exact_mod_cast missed_image_bound n B
    dsimp [q]
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right le (pow_nonneg mreal.le _)
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub zero
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards with n
  have t : (Nat.card (Epi (FreeLattice n) B) : ℝ) + (bad n : ℝ) = (m : ℝ)^n := by
    exact_mod_cast total n
  change 1 - (bad n : ℝ)/(m : ℝ)^n = (Nat.card (Epi (FreeLattice n) B) : ℝ)/(m : ℝ)^n
  field_simp
  linarith

/-- The number of rank-n integer sublattices of index p^k. -/
noncomputable def latticeCount (n p k : ℕ) := Nat.card (AtIndex (FreeLattice n) (p^k))

private theorem finite_lattice_quotient (n : ℕ) {d : ℕ} (hd : d ≠ 0)
    (L : AtIndex (FreeLattice n) d) : Finite (FreeLattice n ⧸ L.val) :=
  (Nat.card_ne_zero.mp (show Nat.card (FreeLattice n ⧸ L.val) ≠ 0 from
    (show Nat.card (FreeLattice n ⧸ L.val) = d from L.property).symm ▸ hd)).2

/-- The cyclic quotient count gives a recursion in the index exponent
for each fixed lattice dimension. -/
theorem count_cyclic_flags (p n k : ℕ) [Fact p.Prime] :
    latticeCount n p k + ∑ j ∈ Finset.range k,
      Nat.card (Epi (FreeLattice n) (rootsOfUnity (p^(j+1)) ℂ)) * latticeCount n p (k-(j+1)) =
        p^k * latticeCount n p k := by
  classical
  let F := FreeLattice n
  let I := AtIndex F (p^k)
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fintype I := @Fintype.ofFinite _ (finite_at_index F _ (pow_ne_zero _ hp.ne_zero))
  let Q (L : I) := F ⧸ L.val
  let (L : I) : Finite (Q L) := finite_lattice_quotient n (pow_ne_zero _ hp.ne_zero) L
  let C (j : ℕ) := rootsOfUnity (p^(j+1)) ℂ
  let entry (L : I) (j : ℕ) := Nat.card (Epi (Q L) (C j))
  have by_group (L : I) : 1 + ∑ j ∈ Finset.range k, entry L j = p^k :=
    cyclic_layers p k (Q L) L.property
  have by_target (j : ℕ) (hj : j ∈ Finset.range k) :
      ∑ L : I, entry L j = Nat.card (Epi F (C j)) * latticeCount n p (k-(j+1)) := by
    have h := integer_lattice_flags n (p^(k-(j+1))) (C j)
    have target_card : Nat.card (C j) = p^(j+1) := Complex.card_rootsOfUnity _
    have exps : k-(j+1)+(j+1) = k := by have := Finset.mem_range.mp hj; omega
    rw [target_card, ← pow_add, exps] at h
    let (L : I) : Finite (Q L →* C j) :=
      Finite.of_injective (fun f : Q L →* C j => (f : Q L → C j)) DFunLike.coe_injective
    change Nat.card (Σ L : I, Epi (Q L) (C j)) = _ at h
    rwa [Nat.card_sigma] at h
  rw [← Finset.sum_congr rfl by_target, Finset.sum_comm]
  have count : latticeCount n p k = Fintype.card I := Nat.card_eq_fintype_card
  calc
    _ = ∑ L : I, (1 + ∑ j ∈ Finset.range k, entry L j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, count, Nat.cast_id]
    _ = _ := by simp [by_group, count, Nat.mul_comm]

/-- The reciprocal of the scale in the registered proper-quotient reduction. -/
noncomputable def modelMass (p k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, ((p : ℝ)-((p : ℝ)⁻¹)^i))⁻¹

private theorem factor_pos (p k : ℕ) [Fact p.Prime] : 0 < (p : ℝ)-((p : ℝ)⁻¹)^k := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : ((p : ℝ)⁻¹)^k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp.le)
  linarith

private theorem mass_sum (p k : ℕ) [Fact p.Prime] :
    (∑ j ∈ Finset.range (k+1), modelMass p j) = (p : ℝ)^k * modelMass p k := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction k with
  | zero => simp [modelMass]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have factor : (p : ℝ)^(k+1)-1 = (p : ℝ)^k*((p : ℝ)-(p : ℝ)⁻¹^k) := by
      rw [pow_succ, mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
    have adj : ((p : ℝ)^(k+1)-1)*modelMass p (k+1) = (p : ℝ)^k * modelMass p k := by
      unfold modelMass
      rw [factor, Finset.prod_range_succ, mul_inv_rev, mul_assoc, ← mul_assoc
        ((p : ℝ)-(p : ℝ)⁻¹^k), mul_inv_cancel₀ (factor_pos p k).ne', one_mul]
    linarith

/-- The normalized index count of the free integer lattice. -/
noncomputable def density (n p k : ℕ) : ℝ :=
  (latticeCount n p k : ℝ) / ((p : ℝ)^k)^n

private theorem count_zero (n p : ℕ) : latticeCount n p 0 = 1 := by
  unfold latticeCount
  rw [pow_zero]
  let : Unique (AtIndex (FreeLattice n) 1) :=
    { default := ⟨⊤, Subgroup.index_top⟩
      uniq := fun L => Subtype.ext (Subgroup.index_eq_one.mp L.property) }
  exact Nat.card_unique

private theorem normalized_recursion (p n k : ℕ) [Fact p.Prime] :
    (∑ j ∈ Finset.range k,
      ((Nat.card (Epi (FreeLattice n) (rootsOfUnity (p^(j+1)) ℂ)) : ℝ) /
        ((p : ℝ)^(j+1))^n) * density n p (k-(j+1))) =
      ((p : ℝ)^k-1)*density n p k := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let Y (j : ℕ) : ℝ := Nat.card (Epi (FreeLattice n) (rootsOfUnity (p^(j+1)) ℂ))
  let Z (j : ℕ) : ℝ := latticeCount n p j
  have counts : Z k + ∑ j ∈ Finset.range k, Y j * Z (k-(j+1)) = (p : ℝ)^k * Z k := by
    dsimp only [Y, Z]
    exact_mod_cast count_cyclic_flags p n k
  calc
    _ = ∑ j ∈ Finset.range k, (Y j * Z (k-(j+1))) / ((p : ℝ)^k)^n := by
      apply Finset.sum_congr rfl
      intro j hj
      have add : j+1+(k-(j+1)) = k := by have := Finset.mem_range.mp hj; omega
      rw [density, div_mul_div_comm, ← mul_pow, ← pow_add, add]
    _ = _ := by
      rw [← Finset.sum_div]
      change _ = ((p : ℝ)^k-1) * (Z k / ((p : ℝ)^k)^n)
      rw [← mul_div_assoc]
      congr 1
      linarith

/-- As the lattice dimension increases, the normalized number of index-p^k
sublattices tends to the exact reciprocal scale for every prime and order. -/
theorem lattice_order_limit (p k : ℕ) [Fact p.Prime] :
    Filter.Tendsto (fun n : ℕ => density n p k) Filter.atTop (nhds (modelMass p k)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [density, count_zero, modelMass]
    | succ k =>
      let C (j : ℕ) := rootsOfUnity (p^(j+1)) ℂ
      have each (j : ℕ) (hj : j ∈ Finset.range (k+1)) := by
        have lower : k+1-(j+1) < k+1 := by omega
        have base := (generating_limit (C j)).mul (ih _ lower)
        have card : Nat.card (C j) = p^(j+1) := Complex.card_rootsOfUnity _
        simp only [card, Nat.cast_pow, one_mul] at base
        exact base
      have sums := tendsto_finsetSum (Finset.range (k+1)) each
      have pos : (p : ℝ)^(k+1)-1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero k)).ne'
      have weight : (∑ j ∈ Finset.range (k+1), modelMass p (k+1-(j+1))) =
          ((p : ℝ)^(k+1)-1)*modelMass p (k+1) := by
        have rev := Finset.sum_range_reflect (modelMass p) (k+1)
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at rev ⊢
        rw [rev]
        have next := mass_sum p (k+1)
        rw [Finset.sum_range_succ] at next
        linarith
      have lim := sums.div_const ((p : ℝ)^(k+1)-1)
      rw [weight, mul_div_cancel_left₀ _ pos] at lim
      apply lim.congr'
      filter_upwards with n
      rw [normalized_recursion, mul_div_cancel_left₀ _ pos]

abbrev QuotientSlice (n p k : ℕ) := AtIndex (Multiplicative (Fin n → ℤ)) (p^k)

abbrev LatticeQuotient {n p k : ℕ} (L : QuotientSlice n p k) :=
  Multiplicative (Fin n → ℤ) ⧸ L.val

theorem finite_quotient {n p k : ℕ} [Fact p.Prime] (L : QuotientSlice n p k) :
    Finite (LatticeQuotient L) :=
  finite_lattice_quotient n (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) L

noncomputable abbrev sliceFintype (n p k : ℕ) [Fact p.Prime] : Fintype (QuotientSlice n p k) :=
  @Fintype.ofFinite _ (finite_at_index _ _ (pow_ne_zero k (Fact.out : p.Prime).ne_zero))

/-- A normalized sum on index-p^k lattices, for an arbitrary real measurement. -/
noncomputable def average (n p k : ℕ) [Fact p.Prime] (f : QuotientSlice n p k → ℝ) : ℝ :=
  letI := sliceFintype n p k
  (∑ L, f L) / ((p : ℝ)^k)^n

/-- Every target B has the fixed-order Hall moment, obtained from a genuine
finite lattice count followed by a limit in the ambient dimension. -/
theorem lattice_quotient_moment (p k b : ℕ) [Fact p.Prime] (B : Type*) [CommGroup B] [Finite B]
    (orderB : Nat.card B = p^b) (small : b ≤ k) :
    Filter.Tendsto (fun n : ℕ => average n p k (fun L => (Nat.card (Epi (LatticeQuotient L) B) : ℝ)))
      Filter.atTop (nhds (modelMass p (k-b))) := by
  have lim := (generating_limit B).mul (lattice_order_limit p (k-b))
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards with n
  let : Fintype (QuotientSlice n p k) := sliceFintype n p k
  let (L : QuotientSlice n p k) : Finite (LatticeQuotient L) := finite_quotient L
  let (L : QuotientSlice n p k) : Finite (LatticeQuotient L →* B) :=
    Finite.of_injective (fun f : LatticeQuotient L →* B => (f : LatticeQuotient L → B))
      DFunLike.coe_injective
  have h := integer_lattice_flags n (p^(k-b)) B
  have add : k-b+b=k := by omega
  rw [orderB, ← pow_add, add] at h
  change Nat.card (Σ L : QuotientSlice n p k, Epi (LatticeQuotient L) B) = _ at h
  rw [Nat.card_sigma] at h
  change _ * density n p (k-b) = average n p k _
  rw [density, average, div_mul_div_comm, orderB, Nat.cast_pow, ← mul_pow, ← pow_add,
    show b+(k-b) = k by omega]
  congr 1
  exact_mod_cast h.symm

end Syxtek.CohenLenstra.LatticeCyclicNormalization
