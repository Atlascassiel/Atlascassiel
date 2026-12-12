import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Two real coordinates of the ideal map, separation and the angular average. -/
namespace Syxtek.OneVector

theorem minors (a b c u v w : ℝ) :
    (b*w-c*v)*a + (c*u-a*w)*b + (a*v-b*u)*c = 0 ∧
    (b*w-c*v)*u + (c*u-a*w)*v + (a*v-b*u)*w = 0 := by
  constructor <;> ring

theorem kernel (a b c u v w x y z : ℝ)
    (hr : x*a+y*b+z*c=0) (hi : x*u+y*v+z*w=0) :
    x*(c*u-a*w)=y*(b*w-c*v) ∧ x*(a*v-b*u)=z*(b*w-c*v) := by
  constructor
  · linear_combination c*hi - w*hr
  · linear_combination v*hr - b*hi

/-- The squared absolute value of a real linear combination of three complex numbers. -/
theorem integral_form (a b c u v w x y z : ℝ) :
    (x*a+y*b+z*c)^2 + (x*u+y*v+z*w)^2 =
    (a^2+u^2)*x^2 + (b^2+v^2)*y^2 + (c^2+w^2)*z^2 +
      2*(b*c+v*w)*y*z + 2*(c*a+w*u)*z*x + 2*(a*b+u*v)*x*y := by ring

theorem norm_gap {z : ℂ} (h : ∃ k : ℤ, ‖z‖^2 = (k : ℝ)) (hz : z ≠ 0) :
    1 ≤ ‖z‖ := by
  obtain ⟨k,hk⟩ := h
  have pos : 0 < (k : ℝ) := hk ▸ pow_pos (norm_pos_iff.mpr hz) 2
  have pos' : (0:ℤ) < k := by exact_mod_cast pos
  have low : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  nlinarith [norm_nonneg z]

theorem separated {A E : Type*} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : A →+ E) (n x e : A) (j m : ℤ)
    (hn : T n = 0) (hx : x = j • n + m • e)
    (gap : ∀ y, T y ≠ 0 → 1 ≤ ‖T y‖)
    (hs : ‖T x‖ < |(m : ℝ)|) : T x = 0 := by
  rw [hx, map_add, map_zsmul, hn, smul_zero, zero_add, map_zsmul] at hs ⊢
  by_cases he : T e = 0
  · rw [he, smul_zero]
  rw [norm_zsmul (𝕜 := ℝ)] at hs
  simp only [Real.norm_eq_abs] at hs
  exact False.elim ((not_lt_of_ge
    (le_mul_of_one_le_right (abs_nonneg (m : ℝ)) (gap e he))) hs)

theorem bezout (p q r x y z a b c : ℤ)
    (h : a*p+b*q+c*r=1) (h1 : x*q=y*p) (h2 : x*r=z*p)
    (h3 : y*r=z*q) :
    ∃ k : ℤ, x=k*p ∧ y=k*q ∧ z=k*r := by
  refine ⟨a*x+b*y+c*z, ?_, ?_, ?_⟩
  · linear_combination -x*h + b*h1 + c*h2
  · linear_combination -y*h - a*h1 + c*h3
  · linear_combination -z*h - a*h2 - b*h3

theorem triples {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : G) (hx : x ≠ 0) :
    (Finset.univ.filter fun y : G => y ≠ 0 ∧ -(x+y) ≠ 0).card =
      Fintype.card G - 2 := by
  have ne : -x ≠ 0 := neg_ne_zero.mpr hx
  have h : (Finset.univ.filter fun y : G => y ≠ 0 ∧ -(x+y) ≠ 0) =
      (Finset.univ.erase 0).erase (-x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, neg_ne_zero, ne_eq, add_eq_zero_iff_neg_eq]
    tauto
  rw [h, Finset.card_erase_of_mem (by simp [ne]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

theorem angular {α : Type*} (μ : (α → ℝ) →ₗ[ℝ] ℝ) (p s : α → ℝ)
    (hpp : μ (fun t => (p t)^2) = 1/8)
    (hps : μ (fun t => p t * (s t)^3) = 1/32)
    (hss : μ (fun t => (s t)^6) = 5/16) :
    μ (fun t => (p t - (s t)^3)^2) = 3/8 := by
  have h : (fun t => (p t - (s t)^3)^2) =
      (fun t => (p t)^2) - (2:ℝ) • (fun t => p t * (s t)^3) +
        (fun t => (s t)^6) := by
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, map_add, map_sub, map_smul, hpp, hps, hss, smul_eq_mul]
  norm_num

theorem small_weight (M d P B : ℝ) (hB : 0 < B) (hd : 0 < d)
    (hM : M^2 ≤ 225*B^14)
    (hP : B^9 ≤ 8*P) (hd' : d ≤ 2*B^4) :
    B * (M^2*d^3) ≤ 14400 * (64*P^3) := by
  calc
    _ ≤ B * (225*B^14 * (2*B^4)^3) := by gcongr
    _ = 1800 * (B^9)^3 := by ring
    _ ≤ 1800 * (8*P)^3 := by gcongr
    _ = 14400 * (64*P^3) := by ring

end Syxtek.OneVector
