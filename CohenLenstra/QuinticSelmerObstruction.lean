import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.ZMod.Basic

namespace Syxtek.CohenLenstra.QuinticSelmer

/-- Rank-nullity for the two local maps in a matched pair of descent classes.
Use the negative of the second localization to make the matching condition a kernel. -/
theorem quintic_local_matching_dimension {k U W V : Type*} [Field k]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup V] [Module k V] (f : U →ₗ[k] V) (g : W →ₗ[k] V) :
    Module.finrank k (LinearMap.range f ⊔ LinearMap.range g : Submodule k V) +
      Module.finrank k (f.coprod g).ker = Module.finrank k U + Module.finrank k W := by
  rw [← LinearMap.range_coprod]
  simpa only [Module.finrank_prod] using (f.coprod g).finrank_range_add_finrank_ker

/-- The two local rank bits give one exceptional sign on the split set. -/
theorem split_local_rank_correction (r a e : ℤ) (ha : a = 0 ∨ a = 1)
    (he : e = 0 ∨ e = 1) :
    2*r-a-e+(if a = e then 1 else 0) =
      2*r+(if a = 0 ∧ e = 0 then 1 else -1) := by
  grind

/-- On class-number valuation two, the corrected torsor dimension separates both shapes. -/
theorem exact_rank_two_from_torsors (r correction torsors rationalRank : ℤ)
    (slice : r = 1 ∨ r = 2) (nonneg : 0 ≤ rationalRank) (typical : rationalRank ≤ 1)
    (descent : torsors = 2*r + correction - rationalRank) :
    r = 2 ↔ 3 ≤ torsors - correction := by
  omega

/-- In a symplectic plane, the orthogonal complement of a line is that line. -/
theorem alternating_plane_line {k : Type*} [Field k] {a b x y : k}
    (nonzero : a ≠ 0 ∨ b ≠ 0) (orthogonal : a*y = b*x) :
    ∃ t : k, x = t*a ∧ y = t*b := by
  rcases nonzero with ha | hb
  · refine ⟨x/a, (div_mul_cancel₀ x ha).symm, ?_⟩
    field_simp
    simpa only [mul_comm y a, mul_comm x b] using orthogonal
  · refine ⟨y/b, ?_, (div_mul_cancel₀ y hb).symm⟩
    field_simp
    simpa only [mul_comm y a, mul_comm x b] using orthogonal.symm

/-- Even two-primary corank at most one forces the rational rank to vanish. -/
theorem nonsplit_typical_rank (corank rationalRank : ℕ) (even : corank % 2 = 0)
    (typical : corank ≤ 1) (bound : rationalRank ≤ corank) : rationalRank = 0 := by
  omega

/-- Frobenius at two on the conductor-eleven curve fixes no line modulo three. -/
theorem two_frobenius_no_root : ∀ t : ZMod 3, t^2 + 2*t + 2 ≠ 0 := by
  decide

end Syxtek.CohenLenstra.QuinticSelmer
