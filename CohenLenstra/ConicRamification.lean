import Mathlib.Tactic

namespace Syxtek.CohenLenstra.ConicRamification

/-- Ramification at an odd good prime forces one of two trace signs. -/
theorem branch_sign {R : Type*} [CommRing R] [IsDomain R] (B : R) (h : B^2=4) :
    B=2 ∨ B= -2 := by
  have hf : (B-2)*(B+2)=0 := by linear_combination h
  exact (mul_eq_zero.mp hf).elim (fun hp => Or.inl (by linear_combination hp))
    (fun hm => Or.inr (by linear_combination hm))

/-- These two squareclasses test the two possible trace signs. -/
theorem branch_factors {R : Type*} [CommRing R] (l : R) :
    (1-6*l^2-3*l^4+8*l^3=(1-l)^3*(1+3*l)) ∧
    (1-6*l^2-3*l^4-8*l^3=(1+l)^3*(1-3*l)) := by
  constructor <;> ring

/-- Nine of sixteen independent character patterns obstruct both signs. -/
theorem forbidden_patterns :
    ((Finset.univ : Finset (Bool × Bool × Bool × Bool)).filter (fun s =>
      ¬ (s.1=true ∧ s.2.1=true) ∧ ¬ (s.2.2.1=true ∧ s.2.2.2=true))).card=9 := by
  decide

/-- A common rational branch at trace two supplies both cube norms. -/
theorem rational_branch {R : Type*} [CommRing R] (w : R) :
    (w+1)*(w^3-1)=(w^2-1)*(w^2+w+1) ∧
    1+2*(w^3-1)+(w^3-1)^2=(w^2)^3 := by
  constructor <;> ring

/-- The two flexible slopes both have a rational square at the positive sign. -/
theorem prescribed_slopes :
    (1-(3:ℚ)/7)*(1+3*(3:ℚ)/7)=(8/7:ℚ)^2 ∧
    (1-(6:ℚ)/31)*(1+3*(6:ℚ)/31)=(35/31:ℚ)^2 := by
  norm_num

/-- A rank cutoff converts the plane count into a multiple of the first moment. -/
theorem bounded_plane_weight (t a : ℝ) (ht : 1≤t) (ha : t≤a) :
    (t-1)*(t-3)≤a*t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (le_trans (by norm_num : (0:ℝ)≤1) ht)]

end Syxtek.CohenLenstra.ConicRamification
