import CohenLenstra.FiniteOrdinaryBounds

/-!
# The exact quadratic conjecture from ordinary arithmetic moments

The proof of the finite-group hypothesis leaves only the estimate for
the mean number of surjections from the actual quadratic class groups.
-/

namespace Syxtek.CohenLenstra

theorem quadratic_limit_from_ordinary_moments
    (h1 : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1) :
    type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture :=
  OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.main
    h1 finite_ordinary_bounds

end Syxtek.CohenLenstra
