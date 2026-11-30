import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Local factors for homogeneous polynomial values in two parameters -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

theorem count_scaled_roots {F : Type*} [Field F] [Fintype F]
    (P : F → Prop) [DecidablePred P] (c : F) (hc : c ≠ 0) :
    (Finset.univ.filter fun x : F => P (x/c)).card = (Finset.univ.filter P).card := by
  classical
  apply Finset.card_bij (fun x _ => x/c)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ eq
    exact (div_left_inj' hc).mp eq
  · intro y hy
    exact ⟨y*c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa [hc] using (Finset.mem_filter.mp hy).2⟩,by simp [hc]⟩

theorem homogeneous_pair_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : F → Prop) [DecidablePred P] (c : F) (hc : c ≠ 0) (k : ℕ) :
    (∑ e : F, (Finset.univ.filter (fun a : F =>
      if e = 0 then a = 0 else P (a/(c*e^k)))).card) =
      (Fintype.card F-1)*(Finset.univ.filter P).card+1 := by
  classical
  let roots := (Finset.univ.filter P).card
  let count (e : F) := (Finset.univ.filter (fun a : F =>
    if e = 0 then a = 0 else P (a/(c*e^k)))).card
  have zeroFiber : (Finset.univ.filter (fun a : F => a = 0)) = {0} := by
    ext a
    simp
  have atZero : count 0 = 1 := by simp [count,zeroFiber]
  have offZero (e : F) (he : e ∈ (Finset.univ : Finset F).erase 0) : count e = roots := by
    have en := (Finset.mem_erase.mp he).1
    simpa only [count,roots,if_neg en] using count_scaled_roots P (c*e^k) (mul_ne_zero hc (pow_ne_zero _ en))
  change (∑ e : F, count e) = (Fintype.card F-1)*roots+1
  rw [← Finset.sum_erase_add Finset.univ count (Finset.mem_univ 0),atZero,
    Finset.sum_congr rfl offZero]
  simp

end Syxtek.CohenLenstra
