import CohenLenstra.TorsionProfiles
import CohenLenstra.OrderedQuotientCounts
import Mathlib.Data.Fin.Tuple.Sort

/-! # The successive ranks of a finite abelian p-group -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

noncomputable def rowRank {m : ℕ} (e : Fin m → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => j ≤ e i).card

theorem row_rank_antitone {m : ℕ} (e : Fin m → ℕ) : Antitone (rowRank e) := by
  intro i j hij
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij.trans (Finset.mem_filter.mp ha).2⟩

theorem sum_min_row_lengths {m : ℕ} (e : Fin m → ℕ) (j : ℕ) :
    (∑ i, min (e i+1) j) = ∑ t ∈ Finset.range j, rowRank e t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step (i : Fin m) : min (e i+1) (j+1) = min (e i+1) j + if j ≤ e i then 1 else 0 := by
      split <;> omega
    rw [Finset.sum_range_succ,← ih]
    simp [step,Finset.sum_add_distrib,rowRank]

theorem profile_row_product (p : ℕ) [Fact p.Prime] {m : ℕ} (e : Fin m → ℕ) (j : ℕ) :
    torsionProfile p (RowProduct p e) j = p^(∑ t ∈ Finset.range j, rowRank e t) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C (i : Fin m) := CyclicRow p (e i)
  let V (i : Fin m) := (powMonoidHom (p^j) : C i →* C i).ker
  let eqv : (powMonoidHom (p^j) : RowProduct p e →* RowProduct p e).ker ≃ ((i : Fin m) → V i) :=
    { toFun := fun b i => ⟨b.val i,congrFun b.property i⟩
      invFun := fun a => ⟨fun i => (a i).val,funext (fun i => (a i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card (i : Fin m) : Nat.card (V i) = p^min (e i+1) j := by
    change Nat.card (powMonoidHom (p^j) : CyclicRow p (e i) →* CyclicRow p (e i)).ker = _
    rw [IsCyclic.card_powMonoidHom_ker,Complex.card_rootsOfUnity,← pow_succ]
    rcases le_total (e i+1) j with h | h
    · rw [min_eq_left h,Nat.gcd_eq_left (pow_dvd_pow p h)]
    · rw [min_eq_right h,Nat.gcd_eq_right (pow_dvd_pow p h)]
  rw [torsionProfile,Nat.card_congr eqv,Nat.card_pi]
  simp only [card,Finset.prod_pow_eq_pow_sum,sum_min_row_lengths]

theorem exists_ordered_row_product (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) : ∃ (m : ℕ) (e : Fin m → ℕ), Antitone e ∧ Nonempty (G ≃* RowProduct p e) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι,_,n,hn,⟨orig⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let C (i : ι) := Multiplicative (ZMod (n i))
  have cards (i : ι) : Nat.card (C i) = n i := by
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    change Nat.card (ZMod (n i)) = n i
    rw [Nat.card_eq_fintype_card,ZMod.card]
  have powers (i : ι) : ∃ j, n i = p^j*p := by
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    let q := Pi.evalMonoidHom C i
    have hq : Function.Surjective q := fun x => ⟨Pi.mulSingle i x,Pi.mulSingle_eq_same i x⟩
    obtain ⟨d,hd⟩ := (hg.of_surjective (q.comp orig.toMonoidHom) (hq.comp orig.surjective)).exists_card_eq
    have h := (cards i).symm.trans hd
    cases d with
    | zero => simp at h; exact False.elim ((hn i).ne' h)
    | succ j => exact ⟨j,by simpa [pow_succ] using h⟩
  choose lengths hlen using powers
  let equivs (i : ι) : C i ≃* CyclicRow p (lengths i) := by
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    exact mulEquivOfCyclicCardEq ((cards i).trans ((hlen i).trans (Complex.card_rootsOfUnity _).symm))
  let m := Fintype.card ι
  let index : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let vals : Fin m → ℕᵒᵈ := fun i => lengths (index i)
  let sorted := (Tuple.sort vals).trans index
  let rows (i : Fin m) := lengths (sorted i)
  have ant : Antitone rows := Tuple.monotone_sort vals
  let reorder : ((i : ι) → CyclicRow p (lengths i)) ≃* RowProduct p rows :=
    { toEquiv := Equiv.piCongrLeft' (fun i => CyclicRow p (lengths i)) sorted.symm
      map_mul' := fun _ _ => rfl }
  exact ⟨m,rows,ant,⟨orig.trans ((MulEquiv.piCongrRight equivs).trans reorder)⟩⟩

theorem row_rank_terminates {m : ℕ} (e : Fin m → ℕ) :
    rowRank e (1+∑ i, e i) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have le := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (e j)) (Finset.mem_univ i)
  have contra := (Finset.mem_filter.mp hi).2
  omega

end Syxtek.CohenLenstra
