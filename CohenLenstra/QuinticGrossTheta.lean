import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.GrossTheta

/-- A subgroup of square order controls a square root of the ambient order. -/
theorem square_order_subgroup {S : Type*} [Group S] (T : Subgroup S)
    (s n : ℕ) (ht : Nat.card T = s^2) (hs : Nat.card S = n^2) : s ∣ n := by
  have h := T.card_subgroup_dvd_card
  rw [ht, hs] at h
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h

/-- Missing the second power forces at most one generator. -/
theorem rank_le_one_of_missing_square (p r n : ℕ) (hd : p^r ∣ n)
    (h₂ : ¬p^2 ∣ n) : r ≤ 1 := by
  by_contra! hr
  exact h₂ ((pow_dvd_pow p (by omega : 2 ≤ r)).trans hd)

/-- The two possible cyclic factors give opposite images under multiplication by five. -/
theorem genuine_lifts_on_cyclic_factors :
    (∀ x : ZMod 5, 5*x = 0) ∧
    (∀ x : ZMod 25, 5*x = 0 ↔ ∃ y : ZMod 25, 5*y = x) := by decide

/-- The two theta coefficients are individually divisible one power earlier. -/
theorem theta_pair_divisibility (a b : ℤ) (k : ℕ)
    (he : (5:ℤ)^(k+1) ∣ 3*a+2*b) (hc : (5:ℤ)^(k+1) ∣ b-a) :
    (5:ℤ)^k ∣ a ∧ (5:ℤ)^k ∣ b := by
  obtain ⟨u, hu⟩ := he
  obtain ⟨v, hv⟩ := hc
  rw [pow_succ] at hu hv
  constructor
  · exact ⟨u-2*v, by nlinarith only [hu, hv]⟩
  · exact ⟨u+3*v, by nlinarith only [hu, hv]⟩

/-- In a paired finite group each positive exponent contributes at least one. -/
theorem number_of_pairs_le_order_exponent (es : List ℕ)
    (pos : ∀ e ∈ es, 0 < e) : es.length ≤ es.sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := pos e (by simp)
    have ht := ih (fun x hx => pos x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Equality forces every pair of cyclic summands to have exponent p. -/
theorem elementary_pairs_of_equality (es : List ℕ) (pos : ∀ e ∈ es, 0 < e)
    (eq : es.sum = es.length) : ∀ e ∈ es, e = 1 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := pos e (by simp)
    have ht : ∀ x ∈ es, 0 < x := fun x hx => pos x (by simp [hx])
    have bound := number_of_pairs_le_order_exponent es ht
    simp only [List.sum_cons, List.length_cons] at eq
    have eone : e = 1 := by omega
    have tail := ih ht (by omega)
    simpa [eone] using tail

/-- A positive partition reaches its entire weight in one part exactly for a singleton. -/
theorem full_depth_iff_one_pair (es : List ℕ) (pos : ∀ e ∈ es, 0 < e) :
    es.sum ∈ es ↔ es.length = 1 := by
  cases es with
  | nil => simp
  | cons e es =>
    cases es with
    | nil => simp
    | cons f fs =>
      have he := pos e (by simp)
      have hf := pos f (by simp)
      simp only [List.length_cons, List.mem_cons, List.sum_cons]
      constructor
      · rintro (h | h | h)
        · omega
        · omega
        · have le := List.le_sum_of_mem h
          omega
      · omega

/-- The surviving coordinate plane is a binary form of discriminant -176. -/
theorem binary_norm_identity (t v : ℤ) :
    (3*t-v)^2 + 44*v^2 = 3*(3*t^2-2*t*v+15*v^2) := by ring

/-- In the group ring in characteristic two, each nontrivial cubic pair is idempotent. -/
theorem cubic_pair_idempotent {R : Type*} [CommRing R] [CharP R 2]
    (u : R) (hu : u^3 = 1) : (u+u^2)^2 = u+u^2 := by
  have four : u^4 = u := by calc
    u^4 = u^3*u := by ring
    _ = u := by rw [hu, one_mul]
  calc
    (u+u^2)^2 = u^2+(2:R)*u^3+u^4 := by ring
    _ = u+u^2 := by rw [show (2:R) = 0 by exact_mod_cast CharP.cast_eq_zero R 2, four]; ring

/-- In a sum over all quadratic-character choices, each complete residue weight has this divisor. -/
theorem character_weight_divisible (signs : List ℤ)
    (hs : ∀ e ∈ signs, e = 1 ∨ e = -1) :
    (2 : ℤ)^signs.length ∣ (signs.map (fun e => 1+e)).prod := by
  induction signs with
  | nil => simp
  | cons a tail ih =>
    have ht : ∀ e ∈ tail, e = 1 ∨ e = -1 :=
      fun e he => hs e (List.mem_cons_of_mem _ he)
    rcases hs a (by simp) with ha | ha
    · subst a
      obtain ⟨c, hc⟩ := ih ht
      refine ⟨c, ?_⟩
      simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
      rw [hc]
      ring
    · simp [ha]

end Syxtek.CohenLenstra.GrossTheta
