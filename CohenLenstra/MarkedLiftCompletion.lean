import Mathlib

namespace Syxtek.CohenLenstra.MarkedLiftCompletion

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem missing_depth_mono (U S T : Submodule K V) (hst : S ≤ T) :
    finrank K S - finrank K ↥(U ⊓ S) ≤ finrank K T - finrank K ↥(U ⊓ T) := by
  have hs := U.finrank_sup_add_finrank_inf_eq S
  have ht := U.finrank_sup_add_finrank_inf_eq T
  have h := Submodule.finrank_mono (sup_le_sup_left hst U)
  omega

theorem missing_depth_bound (U W : Submodule K V) :
    finrank K W - finrank K ↥(U ⊓ W) ≤ finrank K V - finrank K U := by
  have h := U.finrank_sup_add_finrank_inf_eq W
  have h' := Submodule.finrank_le (U ⊔ W)
  omega

theorem power_coordinate (p e j a : ℕ) (hp : 0 < p) (hj : j ≤ e) :
    p^e ∣ p^(e-j)*a ↔ p^j ∣ a := by
  have decomp : p^e = p^(e-j)*p^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [decomp]
  exact Nat.mul_dvd_mul_iff_left (pow_pos hp _)

end Syxtek.CohenLenstra.MarkedLiftCompletion
