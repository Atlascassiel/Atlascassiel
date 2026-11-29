import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

/-!
# Finite linear combinations of ordinary quotient counts

The mass of a combination is the sum of its coefficients. Addition and
scalar multiplication preserve these representations. Two combinations
can share one finite list by putting zero on the unused entries.
-/

namespace Syxtek.CohenLenstra.FiniteLinearStatistics

open scoped BigOperators

abbrev Statistic := ∀ (A : Type) [CommGroup A] [Finite A], ℝ

noncomputable def quotientCount (A : Type) [CommGroup A] (B : CommGrpCat.{0}) : ℝ :=
  Nat.card {f : A →* B // Function.Surjective f}

def Represented (p : ℕ) (S : Statistic) (mass : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (B : I → CommGrpCat.{0}) (a : I → ℝ),
    (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧ (∑ i, a i) = mass ∧
    ∀ (A : Type) [CommGroup A] [Finite A], (∑ i, a i * quotientCount A (B i)) = S A

theorem zero (p : ℕ) : Represented p (fun _ _ _ => 0) 0 := by
  refine ⟨Fin 0,inferInstance,Fin.elim0,Fin.elim0,(fun i => i.elim0),by simp,?_⟩
  intros
  simp

theorem scale {p : ℕ} {S : Statistic} {a : ℝ} (h : Represented p S a) (c : ℝ) :
    Represented p (fun A _ _ => c*S A) (c*a) := by
  obtain ⟨I,inst,B,v,hB,hm,hS⟩ := h
  refine ⟨I,inst,B,fun i => c*v i,hB,?_,?_⟩
  · rw [← Finset.mul_sum,hm]
  · intro A _ _
    simp only [mul_assoc,← Finset.mul_sum,hS]

theorem add {p : ℕ} {S T : Statistic} {a b : ℝ} (hs : Represented p S a) (ht : Represented p T b) :
    Represented p (fun A _ _ => S A+T A) (a+b) := by
  obtain ⟨I,_,B,v,hB,hm,hS⟩ := hs
  obtain ⟨J,_,C,w,hC,hn,hT⟩ := ht
  refine ⟨I ⊕ J,inferInstance,Sum.elim B C,Sum.elim v w,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hB i
    | inr j => exact hC j
  · simp [Fintype.sum_sum_type,hm,hn]
  · intro A _ _
    simp [Fintype.sum_sum_type,hS,hT]

theorem rangeSum {p : ℕ} {S : ℕ → Statistic} {a : ℕ → ℝ}
    (h : ∀ k, Represented p (S k) (a k)) (n : ℕ) :
    Represented p (fun A _ _ => ∑ k ∈ Finset.range n, S k A) (∑ k ∈ Finset.range n, a k) := by
  induction n with
  | zero => simpa using zero p
  | succ n ih => simpa only [Finset.sum_range_succ] using add ih (h n)

theorem commonList {p : ℕ} {S T : Statistic} {a b : ℝ} (hs : Represented p S a) (ht : Represented p T b) :
    ∃ (n : ℕ) (B : Fin n → CommGrpCat.{0}) (l u : Fin n → ℝ),
      (∀ i, Finite (B i) ∧ IsPGroup p (B i)) ∧ (∑ i, l i) = a ∧ (∑ i, u i) = b ∧
      ∀ (A : Type) [CommGroup A] [Finite A], (∑ i, l i * quotientCount A (B i)) = S A ∧
        (∑ i, u i * quotientCount A (B i)) = T A := by
  classical
  obtain ⟨I,_,B,v,hB,hm,hS⟩ := hs
  obtain ⟨J,_,C,w,hC,hn,hT⟩ := ht
  let e := Fintype.equivFin (I ⊕ J)
  let D : I ⊕ J → CommGrpCat.{0} := Sum.elim B C
  let l : I ⊕ J → ℝ := Sum.elim v (fun _ => 0)
  let u : I ⊕ J → ℝ := Sum.elim (fun _ => 0) w
  have hD (i : I ⊕ J) : Finite (D i) ∧ IsPGroup p (D i) := by cases i <;> first | apply hB | apply hC
  have transport (g : I ⊕ J → ℝ) : (∑ i, g (e.symm i)) = ∑ x, g x := e.symm.sum_comp g
  refine ⟨_,D ∘ e.symm,l ∘ e.symm,u ∘ e.symm,fun i => hD (e.symm i),?_,?_,?_⟩
  · simp only [Function.comp_apply,transport,l,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const_zero,add_zero,hm]
  · simp only [Function.comp_apply,transport,u,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const_zero,zero_add,hn]
  · intro A _ _
    have tl := transport (fun i => l i * quotientCount A (D i))
    have tu := transport (fun i => u i * quotientCount A (D i))
    simp only [Function.comp_apply]
    rw [tl,tu]
    simp [l,u,D,Fintype.sum_sum_type,hS,hT]

end Syxtek.CohenLenstra.FiniteLinearStatistics
