import CohenLenstra.ExactOrdinaryCriterion
import CohenLenstra.MixedTorsionMoments

/-! # The exact quadratic conjecture from arithmetic mixed torsion moments -/

namespace Syxtek.CohenLenstra

theorem quadratic_limit_from_mixed_torsion_moments (h : QuadraticMixedTorsionMoments) :
    type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture :=
  quadratic_limit_from_ordinary_moments (arithmetic_H1_iff_mixed_torsion_moments.mpr h)

end Syxtek.CohenLenstra
