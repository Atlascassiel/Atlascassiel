import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Fourier sums over a prescribed quotient class at 3. -/

namespace Syxtek.QuotientBias

abbrev F := ZMod 3

def char3 (x : F) : ℤ := if x = 0 then 2 else -1

theorem scalar (a t : F) :
    (∑ x : F, char3 (a*x+t)) = if a = 0 then 3*char3 t else 0 := by
  revert a t
  decide

theorem gate (x y : F) :
    3 * (if x = 0 then char3 y else 0) =
    char3 y + char3 (x+y) + char3 (x-y) := by
  revert x y
  decide

def lin (a b c t x y z : F) := c*z+(b*y+(a*x+t))

theorem total (a b c t : F) :
    (∑ x : F, ∑ y : F, ∑ z : F, char3 (lin a b c t x y z)) =
    if a = 0 ∧ b = 0 ∧ c = 0 then 27 * char3 t else 0 := by
  unfold lin
  simp_rw [scalar]
  by_cases hc : c = 0
  · simp only [hc, if_true, ← Finset.mul_sum, scalar]
    by_cases hb : b = 0
    · simp only [hb, if_true, ← Finset.mul_sum, scalar]
      by_cases ha : a = 0 <;> simp [ha]
      ring
    · simp [hb]
  · simp [hc]

theorem slice (a b c u v w t : F) (hn : ¬(u = 0 ∧ v = 0 ∧ w = 0)) :
    (∑ x : F, ∑ y : F, ∑ z : F,
      if lin a b c t x y z = 0 then char3 (lin u v w 0 x y z) else 0) =
      9 * ((if a = -u ∧ b = -v ∧ c = -w then char3 t else 0) +
           (if a = u ∧ b = v ∧ c = w then char3 t else 0)) := by
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  have add (x y z : F) : lin a b c t x y z + lin u v w 0 x y z =
      lin (a+u) (b+v) (c+w) t x y z := by unfold lin; ring
  have sub (x y z : F) : lin a b c t x y z - lin u v w 0 x y z =
      lin (a-u) (b-v) (c-w) t x y z := by unfold lin; ring
  simp_rw [Finset.mul_sum, gate, add, sub, Finset.sum_add_distrib]
  rw [total, total, total]
  simp only [hn, if_false, zero_add, add_eq_zero_iff_eq_neg, sub_eq_zero]
  split_ifs <;> ring

abbrev V := F × F × F

def cut (a b c t : F) (n : V) :=
  ∑ x : F, ∑ y : F, ∑ z : F,
    if lin a b c t x y z = 0 then char3 (lin n.1 n.2.1 n.2.2 0 x y z) else 0

theorem project (a b c t : F) (P : V → ℤ) (h : P (0,0,0) = 0)
    (he : P (-a,-b,-c) = P (a,b,c)) :
    (∑ n : V, P n * cut a b c t n) = 18 * char3 t * P (a,b,c) := by
  have aux (n : V) : P n * cut a b c t n =
      (if n = (-a,-b,-c) then 9*char3 t*P n else 0) +
      (if n = (a,b,c) then 9*char3 t*P n else 0) := by
    rcases n with ⟨u,v,w⟩
    by_cases hz : u = 0 ∧ v = 0 ∧ w = 0
    · rcases hz with ⟨rfl,rfl,rfl⟩
      simp [h]
    · unfold cut
      rw [slice a b c u v w t hz]
      simp only [Prod.mk.injEq, neg_eq_iff_eq_neg, eq_comm (a := a), eq_comm (a := b), eq_comm (a := c)]
      split_ifs <;> ring
  simp_rw [aux, Finset.sum_add_distrib]
  simp [he]
  ring

end Syxtek.QuotientBias

#print axioms Syxtek.QuotientBias.scalar
#print axioms Syxtek.QuotientBias.gate
#print axioms Syxtek.QuotientBias.total
#print axioms Syxtek.QuotientBias.slice
#print axioms Syxtek.QuotientBias.project
