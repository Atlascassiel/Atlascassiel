import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Cubic-residue tests for independence -/

namespace Syxtek.CohenLenstra

theorem four_cubic_residues (a b c d : ZMod 3)
    (at97 : b + c + 2*d = 0) (at103 : a + b + c + 2*d = 0)
    (at109 : 2*b + 2*c = 0) (at127 : a + 2*b = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  revert a b c d
  decide

theorem four_class_characters {A : Type*} [AddCommGroup A]
    (e₁ e₂ e₃ e₄ : A) (l₁ l₂ l₃ l₄ : A →+ ZMod 3)
    (h₁ : (l₁ e₁,l₁ e₂,l₁ e₃,l₁ e₄) = (0,1,1,2))
    (h₂ : (l₂ e₁,l₂ e₂,l₂ e₃,l₂ e₄) = (1,1,1,2))
    (h₃ : (l₃ e₁,l₃ e₂,l₃ e₃,l₃ e₄) = (0,2,2,0))
    (h₄ : (l₄ e₁,l₄ e₂,l₄ e₃,l₄ e₄) = (1,2,0,0))
    (a b c d : ℕ) (rel : a • e₁ + b • e₂ + c • e₃ + d • e₄ = 0) :
    (a : ZMod 3) = 0 ∧ (b : ZMod 3) = 0 ∧ (c : ZMod 3) = 0 ∧ (d : ZMod 3) = 0 := by
  simp only [Prod.mk.injEq] at h₁ h₂ h₃ h₄
  have eval (l : A →+ ZMod 3) :
      (a : ZMod 3) * l e₁ + b * l e₂ + c * l e₃ + d * l e₄ = 0 := by
    simpa [nsmul_eq_mul] using congrArg l rel
  apply four_cubic_residues
  · simpa [h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2,mul_comm] using eval l₁
  · simpa [h₂.1,h₂.2.1,h₂.2.2.1,h₂.2.2.2,mul_comm] using eval l₂
  · simpa [h₃.1,h₃.2.1,h₃.2.2.1,h₃.2.2.2,mul_comm] using eval l₃
  · simpa [h₄.1,h₄.2.1,h₄.2.2.1,h₄.2.2.2,mul_comm] using eval l₄

theorem five_cubic_residues (a b c d e : ZMod 3)
    (at13 : 2*b + c + 2*d + e = 0) (at37 : a + c = 0)
    (at43 : a + 2*b + 2*c + d = 0) (at67 : a + b + 2*c = 0)
    (at103 : 2*a + 2*c + e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  revert a b c d e
  decide

end Syxtek.CohenLenstra
