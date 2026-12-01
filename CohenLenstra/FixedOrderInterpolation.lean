import CohenLenstra.CyclicFactorInterpolation
import CohenLenstra.HomImageCounts
import CohenLenstra.HalfOrderTorsion
import CohenLenstra.SylowQuotients

/-! In a finite family of distinct fixed-order abelian groups, the
proper quotient measurements span the individual group indicators.
Each group is presented as a largest cyclic factor times its tail. -/

namespace Syxtek.CohenLenstra.FixedOrderInterpolation

open scoped BigOperators Classical
open CyclicFactorInterpolation

/-- The coordinate which selects exactly one group type. -/
noncomputable def indicator {ι : Type*} (i : ι) : ι → ℝ :=
  fun j => if j = i then 1 else 0

private theorem triangular_span {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (degree : ι → ℕ) (row : ι → ι → ℝ) (inside : ∀ i, row i ∈ S)
    (diag : ∀ i, row i i ≠ 0)
    (zero : ∀ i j, degree i ≤ degree j → j ≠ i → row i j = 0) :
    ∀ i, indicator i ∈ S := by
  suffices induct : ∀ n i, degree i = n → indicator i ∈ S by
    exact fun i => induct (degree i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    let lower := Finset.univ.filter fun j => degree j < degree i
    have lower_mem : (∑ j ∈ lower, row i j • indicator j) ∈ S := by
      refine S.sum_mem fun j hj => S.smul_mem _ (ih _ ?_ j rfl)
      simpa [hi] using (Finset.mem_filter.mp hj).2
    have diff : row i - (∑ j ∈ lower, row i j • indicator j) = row i i • indicator i := by
      funext j
      by_cases eq : j = i
      · subst j
        simp [lower, indicator, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      · by_cases small : degree j < degree i
        · simp [lower, indicator, eq, small, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        · simp [lower, indicator, eq, small, zero i j (Nat.le_of_not_gt small) eq,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have packed := S.sub_mem (inside i) lower_mem
    rw [diff] at packed
    simpa [smul_smul, diag i] using S.smul_mem (row i i)⁻¹ packed

abbrev GroupWithTail (p d : ℕ) (A : Type*) := Multiplicative (ZMod (p^d)) × A

/-- Every nontrivial finite abelian p-group has a largest cyclic direct
factor whose order kills the complement. -/
theorem largest_cyclic_factor (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (A : Type) [CommGroup A] [Finite A] (ha : IsPGroup p A) (order : Nat.card A = p^k) :
    ∃ (d : ℕ) (T : CommGrpCat.{0}), 0 < d ∧ Finite T ∧ IsPGroup p T ∧
      p^d * Nat.card T = p^k ∧ (∀ x : T, x^(p^d) = 1) ∧
      Nonempty (A ≃* GroupWithTail p d T) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, e, sorted, ⟨v⟩⟩ := exists_ordered_row_product p A ha
  cases m with
  | zero =>
    have one : Nat.card (RowProduct p e) = 1 := by rw [RowProduct, Nat.card_pi]; simp
    have impossible := order.symm.trans ((Nat.card_congr v.toEquiv).trans one)
    exact False.elim ((Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt).ne' impossible)
  | succ m =>
    let d := e 0 + 1
    let T := RowProduct p (fun i : Fin m => e i.succ)
    let cut : RowProduct p e ≃* CyclicRow p (e 0) × T :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun x => Fin.cons x.1 x.2
        left_inv := fun x => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have cardZ : Nat.card (Multiplicative (ZMod (p^d))) = p^d := Nat.card_zmod _
    let z : CyclicRow p (e 0) ≃* Multiplicative (ZMod (p^d)) :=
      mulEquivOfCyclicCardEq ((Complex.card_rootsOfUnity _).trans
        ((pow_succ p (e 0)).symm.trans cardZ.symm))
    let w : A ≃* GroupWithTail p d T := v.trans (cut.trans (z.prodCongr (MulEquiv.refl T)))
    let projection := (MonoidHom.snd (Multiplicative (ZMod (p^d))) T).comp w.toMonoidHom
    have onto : Function.Surjective projection := by
      intro t
      exact ⟨w.symm (1,t), congrArg Prod.snd (w.apply_symm_apply (1,t))⟩
    refine ⟨d, CommGrpCat.of T, Nat.zero_lt_succ _, inferInstance,
      ha.of_surjective projection onto, ?_, ?_, ⟨w⟩⟩
    · change p^d * Nat.card T = p^k
      rw [← cardZ, ← Nat.card_prod]
      exact (Nat.card_congr w.toEquiv).symm.trans order
    · intro x
      apply funext
      intro i
      apply Subtype.ext
      have hle : e i.succ + 1 ≤ d := Nat.succ_le_succ (sorted (Fin.zero_le _))
      obtain ⟨c,hc⟩ := pow_dvd_pow p hle
      change ((x i : ℂˣ)^(p^d)) = 1
      have root : (x i : ℂˣ)^((p^(e i.succ))*p) = 1 := (x i).property
      rw [hc, pow_mul, show (x i : ℂˣ)^(p^(e i.succ+1)) = 1 by
        simpa only [pow_succ] using root, one_pow]

/-- Linear combinations of surjection counts to smaller targets whose
order times exponent is at most the given source order. -/
noncomputable def measurements {ι : Type*} (source : ι → Type) [∀ i, CommGroup (source i)]
    (p k : ℕ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {v | ∃ (T : Type) (_ : CommGroup T) (_ : Finite T),
    IsPGroup p T ∧ Nat.card T < p^k ∧
    (∃ u : ℕ, p^u * Nat.card T ≤ p^k ∧ ∀ x : T, x^(p^u) = 1) ∧
    v = fun i => (Nat.card {f : source i →* T // Function.Surjective f} : ℝ)}

attribute [local instance] Syxtek.CohenLenstra.finiteSubgroups

private theorem hom_measurement {ι : Type*} (source : ι → Type) [∀ i, CommGroup (source i)]
    [∀ i, Finite (source i)] (p k : ℕ) (B : Type) [CommGroup B] [Finite B]
    (hb : IsPGroup p B) (small : Nat.card B < p^k)
    (u : ℕ) (budget : p^u * Nat.card B ≤ p^k) (kill : ∀ x : B, x^(p^u) = 1) :
    (fun i => (Nat.card (source i →* B) : ℝ)) ∈ measurements source p k := by
  let mark (H : Subgroup B) (i : ι) : ℝ := Nat.card {f : source i →* H // Function.Surjective f}
  have entry (H : Subgroup B) : mark H ∈ measurements source p k := by
    apply Submodule.subset_span
    exact ⟨H, inferInstance, inferInstance, hb.to_subgroup H, H.card_le_card_group.trans_lt small,
      ⟨u, (Nat.mul_le_mul_left _ H.card_le_card_group).trans budget,
        fun x => Subtype.ext (kill x.val)⟩, rfl⟩
  have eq : (fun i => (Nat.card (source i →* B) : ℝ)) = ∑ H : Subgroup B, mark H := by
    funext i
    rw [card_homs_by_image]
    simp [mark, Finset.sum_apply]
  rw [eq]
  exact (measurements source p k).sum_mem fun H _ => entry H

private theorem adjusted_measurement {ι : Type*} (source : ι → Type) [∀ i, CommGroup (source i)]
    [∀ i, Finite (source i)] (p k : ℕ) (B : Type) [CommGroup B] [Finite B]
    (hb : IsPGroup p B) (small : Nat.card B < p^k)
    (u : ℕ) (budget : p^u * Nat.card B ≤ p^k) (kill : ∀ x : B, x^(p^u) = 1) :
    (fun i => (adjusted (source i) B : ℝ)) ∈ measurements source p k := by
  let S := measurements source p k
  have add_rows {α : Type} (s : Finset α) (f : α → ι → ℝ) (hf : ∀ a ∈ s, f a ∈ S) :
      (fun i => ∑ a ∈ s, f a i) ∈ S := by
    have eq : (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, f a := by
      ext i; simp [Finset.sum_apply]
    rw [eq]
    exact S.sum_mem hf
  simp only [adjusted, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply add_rows
  intro H _
  exact S.smul_mem _ (hom_measurement source p k H (hb.to_subgroup H)
    (H.card_le_card_group.trans_lt small) u ((Nat.mul_le_mul_left _ H.card_le_card_group).trans budget)
    (fun x => Subtype.ext (kill x.val)))

/-- For a family of distinct group types of fixed order, with each largest
cyclic factor displayed, proper quotient counts span every type indicator. -/
theorem fixed_order_indicators (p k : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι]
    (d : ι → ℕ) (T : ι → Type) [∀ i, CommGroup (T i)] [∀ i, Finite (T i)]
    (positive : ∀ i, 0 < d i) (order : ∀ i, p^(d i) * Nat.card (T i) = p^k)
    (primary : ∀ i, IsPGroup p (T i)) (kill : ∀ i (x : T i), x^(p^(d i)) = 1)
    (unique : ∀ i j, Nonempty (GroupWithTail p (d i) (T i) ≃*
      GroupWithTail p (d j) (T j)) → i = j) :
    ∀ i, indicator i ∈ measurements (fun j => GroupWithTail p (d j) (T j)) p k := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let A (i : ι) := GroupWithTail p (d i) (T i)
  let row (i j : ι) : ℝ := adjusted (A j) (T i)
  have inside (i : ι) : row i ∈ measurements A p k := by
    have long : 1 < p^(d i) := Nat.one_lt_pow (positive i).ne' (Fact.out : p.Prime).one_lt
    have pos : 0 < Nat.card (T i) := Nat.card_pos
    exact adjusted_measurement A p k (T i) (primary i) (by rw [← order i]; nlinarith)
      (d i) (order i).le (kill i)
  apply triangular_span _ d row inside
  · intro i
    change (↑(adjusted (GroupWithTail p (d i) (T i)) (T i)) : ℝ) ≠ 0
    rw [reads_tail_type _ _ _ (kill i) le_rfl, if_pos ⟨MulEquiv.refl _⟩]
    let : Finite (T i ≃* T i) :=
      Finite.of_injective (fun e : T i ≃* T i => (e : T i → T i)) DFunLike.coe_injective
    have pos₁ : 0 < Nat.card (T i) := Nat.card_pos
    have pos₂ : 0 < Nat.card (T i ≃* T i) := Nat.card_pos
    positivity
  · intro i j hle hne
    have ppos : 0 < p := (Fact.out : p.Prime).pos
    have len : p^(d i) ≤ p^(d j) := Nat.pow_le_pow_right ppos hle
    have cross : p^(d i) * Nat.card (T j) ≤ p^(d i) * Nat.card (T i) :=
      (Nat.mul_le_mul_right _ len).trans_eq ((order j).trans (order i).symm)
    have size := Nat.le_of_mul_le_mul_left cross (Nat.pow_pos ppos)
    have kills (x : T i) : x^(p^(d j)) = 1 := by
      obtain ⟨n, hn⟩ := pow_dvd_pow p hle
      rw [hn, pow_mul, kill i, one_pow]
    have different : ¬ Nonempty (T j ≃* T i) := by
      rintro ⟨e⟩
      have card := Nat.card_congr e.toEquiv
      have products := (order j).trans (order i).symm
      rw [card] at products
      have powers := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := T i)) products
      have lengths := congrArg (fun a : ℕ => a.factorization p) powers
      simp only [Nat.factorization_pow_self (Fact.out : p.Prime)] at lengths
      have left : Multiplicative (ZMod (p^(d j))) ≃* Multiplicative (ZMod (p^(d i))) := by
        rw [lengths]
      exact hne (unique j i ⟨left.prodCongr e⟩)
    change (↑(adjusted (GroupWithTail p (d j) (T j)) (T i)) : ℝ) = 0
    rw [reads_tail_type _ _ _ kills size, if_neg different, Int.cast_zero]

/-- All finite abelian p-groups of one order, including isomorphic copies. -/
structure OrderModel (p k : ℕ) where
  group : CommGrpCat.{0}
  finite : Finite group
  primary : IsPGroup p group
  order : Nat.card group = p^k

private abbrev ProfileCode (p k : ℕ) := Fin (k+1) → Fin (p^k+1)

private noncomputable def code {p k : ℕ} (M : OrderModel p k) : ProfileCode p k :=
  fun j => ⟨torsionProfile p M.group j, by
    let : Finite M.group := M.finite
    have bound : torsionProfile p M.group j ≤ Nat.card M.group :=
      (powMonoidHom (p^(j : ℕ)) : M.group →* M.group).ker.card_le_card_group
    rw [M.order] at bound
    omega⟩

private theorem code_eq_iff {p k : ℕ} [Fact p.Prime] (M N : OrderModel p k) :
    code M = code N ↔ Nonempty (M.group ≃* N.group) := by
  let : Finite M.group := M.finite
  let : Finite N.group := N.finite
  constructor
  · intro eq
    apply (HalfOrderTorsion.iso_iff_half_torsion p k M.group N.group M.primary N.primary
      M.order N.order).mpr
    intro j hj
    exact congrArg Fin.val (congrFun eq ⟨j, by omega⟩)
  · rintro ⟨e⟩
    funext j
    exact Fin.ext (torsion_profile_congr e p j)

private abbrev Realized (p k : ℕ) := {c : ProfileCode p k // ∃ M : OrderModel p k, code M = c}

private noncomputable def representative {p k : ℕ} (i : Realized p k) : OrderModel p k :=
  i.property.choose

private theorem represents {p k : ℕ} (i : Realized p k) : code (representative i) = i.val :=
  i.property.choose_spec

private noncomputable def index {p k : ℕ} (M : OrderModel p k) : Realized p k :=
  ⟨code M, M, rfl⟩

private theorem surjections_congr {U V T : Type*} [Group U] [Group V] [Group T] (e : U ≃* V) :
    Nat.card {f : U →* T // Function.Surjective f} =
      Nat.card {f : V →* T // Function.Surjective f} := by
  let h : (U →* T) ≃ (V →* T) :=
    { toFun := fun f => f.comp e.symm.toMonoidHom, invFun := fun f => f.comp e.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun x => by simp
      right_inv := fun f => MonoidHom.ext fun x => by simp }
  apply Nat.card_congr (Equiv.subtypeEquiv h (fun f => ?_))
  constructor
  · exact fun hf => hf.comp e.symm.surjective
  · intro hf t
    obtain ⟨y,hy⟩ := hf t
    exact ⟨e.symm y, hy⟩

/-- On *all* finite abelian p-groups of order p^k, the indicator of any
specified type lies in the span of the smaller, exponent-bounded tests. -/
theorem all_order_indicators (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (G : OrderModel p k) :
    (fun M : OrderModel p k => if Nonempty (M.group ≃* G.group) then (1 : ℝ) else 0) ∈
      measurements (fun M : OrderModel p k => (M.group : Type)) p k := by
  let : Fintype (Realized p k) := Fintype.ofFinite _
  have decomp (i : Realized p k) := by
    let M := representative i
    let : Finite M.group := M.finite
    exact largest_cyclic_factor p k hk M.group M.primary M.order
  choose d T positive finite primary order kill isos using decomp
  let (i : Realized p k) : Finite (T i) := finite i
  let A (i : Realized p k) := GroupWithTail p (d i) (T i)
  let e (i : Realized p k) : (representative i).group ≃* A i := (isos i).some
  have unique (i j : Realized p k) (v : Nonempty (A i ≃* A j)) : i = j := by
    obtain ⟨v⟩ := v
    apply Subtype.ext
    rw [← represents i, ← represents j]
    exact (code_eq_iff _ _).mpr ⟨(e i).trans (v.trans (e j).symm)⟩
  let allSource (M : OrderModel p k) : Type := M.group
  let S := measurements allSource p k
  let pull : (Realized p k → ℝ) →ₗ[ℝ] (OrderModel p k → ℝ) :=
    { toFun := fun f M => f (index M), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have preserve : measurements A p k ≤ S.comap pull := by
    apply Submodule.span_le.mpr
    rintro v ⟨B, comm, fin, primaryB, small, budget, rfl⟩
    change (fun M : OrderModel p k => (Nat.card {f : A (index M) →* B // Function.Surjective f} : ℝ)) ∈ S
    have eq (M : OrderModel p k) : Nonempty ((representative (index M)).group ≃* M.group) :=
      (code_eq_iff _ _).mp (represents (index M))
    have ident (M : OrderModel p k) := surjections_congr (T := B)
      ((e (index M)).symm.trans (eq M).some)
    simp_rw [ident]
    exact Submodule.subset_span ⟨B, comm, fin, primaryB, small, budget, rfl⟩
  have result := preserve (fixed_order_indicators p k d (fun i => (T i : Type))
    positive order primary kill unique (index G))
  change (fun M : OrderModel p k => indicator (index G) (index M)) ∈ S at result
  have same (M : OrderModel p k) : index M = index G ↔ Nonempty (M.group ≃* G.group) :=
    Subtype.ext_iff.trans (code_eq_iff M G)
  simpa only [indicator, same] using result

private structure Target (p k : ℕ) where
  group : CommGrpCat.{0}
  finite : Finite group
  primary : IsPGroup p group
  small : Nat.card group < p^k
  bound : ∃ u : ℕ, p^u * Nat.card group ≤ p^k ∧ ∀ x : group, x^(p^u) = 1

/-- One finite list of proper targets and real coefficients reads the chosen
Sylow type from surjections out of every finite abelian ambient group in
the order slice. Each target has order times exponent at most p^k. -/
theorem proper_quotient_interpolation (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (G : Type) [CommGroup G] [Finite G] (hg : IsPGroup p G) (orderG : Nat.card G = p^k) :
    ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (b : Fin n → ℕ) (a : Fin n → ℝ),
      (∀ i, Finite (B i) ∧ IsPGroup p (B i) ∧ Nat.card (B i) = p^(b i) ∧ b i < k ∧
        ∀ x : B i, x^(p^(k-b i)) = 1) ∧
      ∀ (A : CommGrpCat.{0}), Finite A → (Nat.card A).factorization p = k →
        (if ∃ P : Sylow p A, Nonempty (P ≃* G) then (1 : ℝ) else 0) =
          ∑ i, a i * (Nat.card {f : A →* B i // Function.Surjective f} : ℝ) := by
  let val (t : Target p k) (M : OrderModel p k) : ℝ :=
    Nat.card {f : M.group →* t.group // Function.Surjective f}
  have eqspan : measurements (fun M : OrderModel p k => (M.group : Type)) p k =
      Submodule.span ℝ (Set.range val) := by
    unfold measurements
    congr 1
    ext v
    constructor
    · rintro ⟨T, comm, fin, primary, small, bd, rfl⟩
      exact ⟨⟨CommGrpCat.of T, fin, primary, small, bd⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.group, inferInstance, t.finite, t.primary, t.small, t.bound, rfl⟩
  let modelG : OrderModel p k := ⟨CommGrpCat.of G, inferInstance, hg, orderG⟩
  have ordinary := all_order_indicators p k hk modelG
  rw [eqspan] at ordinary
  obtain ⟨coef,hcoef⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ordinary
  let J := ↥coef.support
  let n := Fintype.card J
  let pack : Fin n ≃ J := (Fintype.equivFin J).symm
  let pick (i : Fin n) : Target p k := (pack i).val
  let (i : Fin n) : Finite (pick i).group := (pick i).finite
  choose b hb using fun i : Fin n => (pick i).primary.exists_card_eq
  refine ⟨n, fun i => (pick i).group, b, fun i => coef (pick i), ?_, ?_⟩
  · intro i
    have small := (pick i).small
    rw [hb i] at small
    have blt : b i < k := by
      by_contra! h
      exact small.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)
    refine ⟨inferInstance, (pick i).primary, hb i, blt, ?_⟩
    obtain ⟨u,budget,kill⟩ := (pick i).bound
    rw [hb i, ← pow_add] at budget
    have length : u+b i ≤ k := by
      by_contra! h
      exact budget.not_gt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt h)
    obtain ⟨m,hm⟩ := pow_dvd_pow p (show u ≤ k-b i by omega)
    intro x
    rw [hm, pow_mul, kill, one_pow]
  · intro A finA hA
    let : Finite A := finA
    let P : Sylow p A := Classical.choice inferInstance
    let : Unique (Sylow p A) := P.unique_of_normal (by infer_instance)
    let M : OrderModel p k := ⟨CommGrpCat.of P, inferInstance, P.isPGroup',
      by rw [P.card_eq_multiplicity, hA]⟩
    have event : (∃ Q : Sylow p A, Nonempty (Q ≃* G)) ↔ Nonempty (M.group ≃* modelG.group) := by
      constructor
      · rintro ⟨Q,e⟩
        rwa [Subsingleton.elim Q P] at e
      · exact fun e => ⟨P,e⟩
    have same : @ite ℝ (∃ Q : Sylow p A, Nonempty (Q ≃* G)) (Classical.propDecidable _) 1 0 =
        (if Nonempty (M.group ≃* modelG.group) then (1 : ℝ) else 0) := by
      by_cases h : ∃ Q : Sylow p A, Nonempty (Q ≃* G)
      · rw [if_pos h, if_pos (event.mp h)]
      · rw [if_neg h, if_neg (fun g => h (event.mpr g))]
    calc
      _ = (if Nonempty (M.group ≃* modelG.group) then (1 : ℝ) else 0) := same
      _ = (coef.sum fun t c => c • val t) M := (congrFun hcoef M).symm
      _ = ∑ t ∈ coef.support, coef t * val t M := by
        simp [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ j : J, coef j.val * val j.val M := (coef.support.sum_coe_sort _).symm
      _ = ∑ i : Fin n, coef (pick i) * val (pick i) M :=
        (pack.sum_comp (fun j : J => coef j.val * val j.val M)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [val, M, ← card_surjections_sylow p P (pick i).primary]

end Syxtek.CohenLenstra.FixedOrderInterpolation
