import Mathlib
open Polynomial

namespace Syxtek.CohenLenstra.ShapePrecision

theorem column_ideal_det {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (I : n → Ideal R) (h : ∀ i j, M j i ∈ I i) :
    M.det ∈ ∏ i, I i := by
  rw [Matrix.det_apply']
  exact Submodule.sum_mem _ fun σ _ =>
    Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ => h i (σ i))

theorem characteristic_column_ideals {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (I : n → Ideal R[X]) (hX : ∀ i, X ∈ I i)
    (hM : ∀ i j, C (M j i) ∈ I i) : M.charpoly ∈ ∏ i, I i := by
  refine column_ideal_det M.charmatrix I ?_
  intro i j
  by_cases h : j = i
  · subst j
    rw [Matrix.charmatrix_apply_eq M i]
    exact (I i).sub_mem (hX i) (hM i i)
  · rw [Matrix.charmatrix_apply_ne M j i h]
    exact (I i).neg_mem (hM i j)

theorem tail_length (k : ℕ) (hk : 0 < k) (e : List ℕ) (hp : ∀ x ∈ e, 0 < x) :
    e.length ≤ (e.map (min k)).sum := by
  induction e with
  | nil => simp
  | cons a t ih =>
    have ha := hp a (by simp)
    have ht := ih (fun x hx => hp x (by simp [hx]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem single_tail (k : ℕ) (hk : 2 ≤ k) (e : List ℕ) (hp : ∀ x ∈ e, 0 < x)
    (hs : (e.map (min k)).sum = 1) : e = [1] := by
  have hl := tail_length k (by omega) e hp
  rw [hs] at hl
  match e with
  | [] => simp at hs
  | [a] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have ha : a = 1 := by omega
    rw [ha]
  | a :: b :: t => simp at hl

theorem cubic_layer_factor {R : Type*} [Ring R] (m : R) :
    (1 + 3 * m)^3 - 1 = 9 * m * (1 + 3 * m + 3 * m^2) := by noncomm_ring

theorem triangular_charpoly {R : Type*} [CommRing R] (q u : R) :
    (!![q, u; 0, q]).charpoly = (X - C q)^2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [pow_two]

end Syxtek.CohenLenstra.ShapePrecision
