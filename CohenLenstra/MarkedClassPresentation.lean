import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic

/-! # Reconstructing an abelian group from an index-m subgroup and one mark

When x maps to 1 in Z/m, the class of m x lies in the kernel. Adjoining
one integer generator and imposing this single relation recovers the group.
-/

namespace Syxtek.CohenLenstra

variable {A : Type*} [AddCommGroup A] {m : ℕ}

def liftedMultiple (f : A →+ ZMod m) (x : A) (hx : f x = 1) : f.ker :=
  ⟨(m : ℤ) • x, by
    change f ((m : ℤ) • x) = 0
    simp [hx]⟩

private def markedEvaluation (f : A →+ ZMod m) (x : A) : f.ker × ℤ →+ A where
  toFun y := y.1.val + y.2 • x
  map_zero' := by simp
  map_add' := by
    rintro ⟨a,n⟩ ⟨b,k⟩
    change (a.val+b.val)+(n+k) • x = (a.val+n • x)+(b.val+k • x)
    rw [add_zsmul]
    abel

private theorem markedEvaluation_onto (f : A →+ ZMod m) (x : A) (hx : f x = 1) :
    Function.Surjective (markedEvaluation f x) := by
  intro a
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (f a)
  have h : a - k • x ∈ f.ker := by
    change f (a - k • x) = 0
    simp [map_zsmul,hx,hk]
  exact ⟨(⟨a-k • x,h⟩,k),sub_add_cancel _ _⟩

theorem markedEvaluation_kernel (f : A →+ ZMod m) (x : A) (hx : f x = 1) :
    (markedEvaluation f x).ker =
      AddSubgroup.zmultiples (-liftedMultiple f x hx,(m : ℤ)) := by
  ext ⟨b,n⟩
  constructor
  · intro h
    change b.val+n • x=0 at h
    have h0 : (n : ZMod m)=0 := by
      simpa [map_zsmul,hx,show f b.val=0 from b.property] using congrArg f h
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    subst n
    refine ⟨k,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change k • -((m : ℤ) • x) = b.val
      rw [smul_neg,smul_smul,mul_comm]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · change k • (m:ℤ) = (m:ℤ)*k
      simp [mul_comm]
  · rintro ⟨k,h⟩
    change markedEvaluation f x (b,n) = 0
    rw [← h,map_zsmul]
    change k • (-((m:ℤ) • x)+(m:ℤ) • x) = 0
    simp

noncomputable def markedClassEquiv (f : A →+ ZMod m) (x : A) (hx : f x = 1) :
    ((f.ker × ℤ) ⧸ AddSubgroup.zmultiples (-liftedMultiple f x hx,(m : ℤ))) ≃+ A :=
  (QuotientAddGroup.quotientAddEquivOfEq (markedEvaluation_kernel f x hx).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (markedEvaluation_onto f x hx))

end Syxtek.CohenLenstra
