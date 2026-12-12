module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.ShiftedCounts

variable {R I H : Type*} [CommRing R] [Fintype I] [Fintype H]

theorem grid_energy (A B : I → H → R) (D : I → I → R)
    (orth : ∀ i j, ∑ h, A i h * B j h = D i j) :
    (∑ h, (∑ i, A i h) * (∑ j, B j h)) = ∑ i, ∑ j, D i j :=
  calc
    _ = ∑ h, ∑ i, ∑ j, A i h * B j h :=
      Finset.sum_congr rfl (fun _ _ =>
        (Finset.sum_mul ..).trans (Finset.sum_congr rfl (fun _ _ => Finset.mul_sum ..)))
    _ = ∑ i, ∑ h, ∑ j, A i h * B j h := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun i _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl (fun j _ => orth i j)))

theorem grid_total (A : I → H → R) (D : I → R) (M : R)
    (orth : ∀ i, ∑ h, A i h = D i) :
    (∑ h : H, (M + ∑ i, A i h)) = (Fintype.card H : R)*M + ∑ i, D i := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_comm (s := (Finset.univ : Finset H)) (t := (Finset.univ : Finset I)), orth]

theorem recover [DecidableEq H] (o : H) (A : H → R) (P M D : R)
    (hA : ∑ h, A h = P*(M+D)) :
    P*M - (∑ h ∈ Finset.univ.erase o, A h) = A o - P*D := by
  linear_combination -hA - Finset.sum_erase_add (Finset.univ : Finset H) A (Finset.mem_univ o)

theorem clip_exact {L : Type*} [LinearOrder L] {x lo hi : L}
    (hlo : lo ≤ x) (hhi : x ≤ hi) : max lo (min hi x) = x :=
  (congrArg (max lo) (min_eq_right hhi)).trans (max_eq_right hlo)

theorem repeated_determinant (a b c d v u : ℤ)
    (h : a*b*c-v^3 = a*b*d-u^3) : a*b ∣ v^3-u^3 :=
  ⟨c-d, by linear_combination -h⟩

theorem common_factor (a b x y v z : R) :
    a*b*(a*x^3+b*y^3-3*v*x*y*z)+v^3*z^3 =
    a*b*(a*x^3+b*y^3-3*x*y*(v*z))+(v*z)^3 := by ring

theorem geometric_zero [IsDomain R] (e T : R) (he : e ≠ 1) (h : e*T=T) :
    T = 0 :=
  (mul_eq_zero.mp ((sub_mul e 1 T).trans
    ((congrArg₂ (· - ·) h (one_mul T)).trans (sub_self T)))).resolve_left (sub_ne_zero.mpr he)

theorem clip_bounds {L : Type*} [LinearOrder L] (a lo hi : L) (h : lo ≤ hi) :
    lo ≤ max lo (min hi a) ∧ max lo (min hi a) ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

end Syxtek.CohenLenstra.ShiftedCounts

#print axioms Syxtek.CohenLenstra.ShiftedCounts.grid_energy
#print axioms Syxtek.CohenLenstra.ShiftedCounts.grid_total
#print axioms Syxtek.CohenLenstra.ShiftedCounts.recover
#print axioms Syxtek.CohenLenstra.ShiftedCounts.clip_exact
#print axioms Syxtek.CohenLenstra.ShiftedCounts.repeated_determinant
#print axioms Syxtek.CohenLenstra.ShiftedCounts.common_factor
#print axioms Syxtek.CohenLenstra.ShiftedCounts.geometric_zero
#print axioms Syxtek.CohenLenstra.ShiftedCounts.clip_bounds
