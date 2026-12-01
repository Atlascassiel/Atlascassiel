import Mathlib

/-! The conditional probability of the split group at order p² from
two ordinary counts in degree p fields. Syxtek (@Atlascassiel), with Codex. -/

namespace Syxtek.CohenLenstra.DihedralClassOrders

open Filter
open scoped Topology

/-- C counts cyclic quadratic groups. S counts p+1 degree-p fields
for each quadratic field with the split group of order p². -/
theorem order_two_shape_error (p C S : ℝ) (hp : p ≠ 0) (total : (p+1)*C+S ≠ 0) :
    S/((p+1)*C+S)-1/p^2 = (p+1)*((p-1)*S-C)/(p^2*((p+1)*C+S)) := by
  field_simp
  ring

/-- Under positive cyclic counts, the order-p² conditional shape law
is equivalent to a ratio between the two degree-p field counts. -/
theorem order_two_shape_limit (p : ℝ) (hp : 1 < p) (C S : ℕ → ℝ)
    (hc : ∀ᶠ x in atTop, 0 < C x) (hs : ∀ x, 0 ≤ S x) :
    Tendsto (fun x => S x/((p+1)*C x+S x)) atTop (𝓝 (1/p^2)) ↔
    Tendsto (fun x => S x/C x) atTop (𝓝 (1/(p-1))) := by
  let P := fun x => S x/((p+1)*C x+S x)
  let R := fun x => S x/C x
  have pp : 0 < p := by linarith
  have pf : 0 < p+1 := by linarith
  have pm : 0 < p-1 := by linarith
  have hsq : 1 < p^2 := by nlinarith [mul_pos pm pf]
  have hsmall : (1:ℝ)/p^2 < 1 := (div_lt_one (by positivity)).2 hsq
  constructor
  · intro h
    change Tendsto P atTop (𝓝 (1/p^2)) at h
    have hlim := (h.const_mul (p+1)).div (tendsto_const_nhds.sub h) (sub_ne_zero.mpr hsmall.ne')
    have val : (p+1)*(1/p^2)/(1-1/p^2) = 1/(p-1) := by
      apply (div_eq_div_iff (sub_ne_zero.mpr hsmall.ne') pm.ne').2
      field_simp [pp.ne']
      ring
    rw [val] at hlim
    apply hlim.congr'
    filter_upwards [hc] with x hx
    dsimp [P]
    have htotal : 0 < (p+1)*C x+S x := add_pos_of_pos_of_nonneg (mul_pos pf hx) (hs x)
    have hfrac : S x/((p+1)*C x+S x) < 1 :=
      (div_lt_one htotal).2 (by linarith [mul_pos pf hx])
    field_simp [htotal.ne',hx.ne',sub_ne_zero.mpr hfrac.ne']
    ring
  · intro h
    change Tendsto R atTop (𝓝 (1/(p-1))) at h
    have hpole : 0 < (p+1)+1/(p-1) := by positivity
    have hlim := h.div (tendsto_const_nhds.add h) hpole.ne'
    have val : (1/(p-1))/((p+1)+1/(p-1)) = 1/p^2 := by
      field_simp [pp.ne',pm.ne',hpole.ne']
      ring
    rw [val] at hlim
    apply hlim.congr'
    filter_upwards [hc] with x hx
    dsimp [R]
    have ht : 0 < (p+1)*C x+S x := add_pos_of_pos_of_nonneg (mul_pos pf hx) (hs x)
    have hdiv : 0 < (p+1)+S x/C x := add_pos_of_pos_of_nonneg pf (div_nonneg (hs x) hx.le)
    field_simp [ht.ne',hx.ne',hdiv.ne']

end Syxtek.CohenLenstra.DihedralClassOrders
