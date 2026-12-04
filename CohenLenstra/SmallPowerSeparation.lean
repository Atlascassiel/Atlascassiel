module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Uniqueness of normalized quadratic ideal coordinates below the discriminant. -/

public section

namespace CohenLenstraWork.SmallPowerSeparation

theorem scalar_of_small_norm {q u x y N : ℤ} (small : 4*N < q) (hq : 0 < q)
    (norm : (2*x+u*y)^2+q*y^2=4*N) : y=0 := by
  by_contra h
  have one : 1 ≤ y^2 := by have := sq_pos_of_ne_zero h; omega
  nlinarith only [norm,small,sq_nonneg (2*x+u*y),mul_nonneg hq.le (sub_nonneg.mpr one)]

/-- With y = 0 the norm and three divisibilities force normalized ideals to coincide. -/
theorem normalized_scalar_witness {a b t s x : ℤ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hta : t < a) (hs : 0 ≤ s) (hsb : s < b)
    (norm : x^2=a*b) (left : a ∣ x) (right : b ∣ x) (orientation : a*b ∣ x*(s-t)) :
    a=b ∧ t=s := by
  obtain ⟨k,hk⟩ := left
  obtain ⟨l,hl⟩ := right
  have hkl : k*l=1 := by
    apply mul_left_cancel₀ (mul_ne_zero ha.ne' hb.ne')
    calc
      (a*b)*(k*l) = (a*k)*(b*l) := by ring
      _ = x^2 := by rw [← hk,← hl,pow_two]
      _ = (a*b)*1 := by simpa only [mul_one] using norm
  have sign : x=a ∨ x = -a := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hkl with h | h
    · exact Or.inl (by simpa [h] using hk)
    · exact Or.inr (by simpa [h] using hk)
  have ab : a=b := by
    apply mul_left_cancel₀ ha.ne'
    rcases sign with hx | hx <;> rw [hx] at norm <;> nlinarith only [norm]
  subst b
  have div : a ∣ s-t := by
    obtain ⟨m,hm⟩ := orientation
    rcases sign with h | h
    · rw [h] at hm
      exact ⟨m,mul_left_cancel₀ ha.ne' (by simpa only [mul_assoc] using hm)⟩
    · rw [h] at hm
      refine ⟨-m,mul_left_cancel₀ ha.ne' ?_⟩
      nlinarith only [hm]
  have hm : t % a = s % a := Int.modEq_iff_dvd.mpr div
  exact ⟨rfl,by simpa only [Int.emod_eq_of_lt ht hta,Int.emod_eq_of_lt hs hsb] using hm⟩

/-- The norm equation and all three divisibilities identify normalized ideals when 4ab<|D|. -/
theorem normalized_pair_of_small_witness {q u v a b t s x y : ℤ} (disc : q=4*v-u^2)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hta : t < a)
    (hs : 0 ≤ s) (hsb : s < b) (small : 4*a*b < q) (norm : x^2+u*x*y+v*y^2=a*b)
    (left : a ∣ x-t*y) (right : b ∣ x+(s+u)*y)
    (orientation : a*b ∣ s*x-v*y-t*(x+(s+u)*y)) : a=b ∧ t=s := by
  have id : (2*x+u*y)^2+q*y^2=4*(a*b) := by rw [disc,← norm]; ring
  have y0 := scalar_of_small_norm (by simpa only [mul_assoc] using small) hq id
  subst y
  apply normalized_scalar_witness ha hb ht hta hs hsb (by simpa using norm)
    (by simpa using left) (by simpa using right)
  simpa [mul_sub,mul_comm] using orientation

end CohenLenstraWork.SmallPowerSeparation
