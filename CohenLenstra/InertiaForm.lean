import Mathlib

namespace Syxtek.CohenLenstra.InertiaForm

open Module Submodule

theorem form_discriminant (p q t c : ℤ) :
    (q * (2 + p*t))^2 - 4 * (1 + p*t + p^2*c) * q^2 =
      (p*q)^2 * (t^2 - 4*c) := by ring

theorem fixed_cokernel_dimension {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (f : V →ₗ[k] V) :
    finrank k (LinearMap.ker f) = finrank k (V ⧸ LinearMap.range f) := by
  have hr := f.finrank_range_add_finrank_ker
  have hq := (LinearMap.range f).finrank_quotient_add_finrank
  omega

theorem marked_fixed_rank {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (f : V →ₗ[k] V)
    (v : V ⧸ LinearMap.range f) [Decidable (v = 0)] :
    finrank k ((V ⧸ LinearMap.range f) ⧸ (k ∙ v)) +
      (if v = 0 then 0 else 1) = finrank k (LinearMap.ker f) := by
  have line_rank : finrank k (k ∙ v) = (if v = 0 then 0 else 1) := by
    split
    next hv =>
      have hz : k ∙ v = (⊥ : Submodule k (V ⧸ LinearMap.range f)) := by
        rw [hv]
        exact Submodule.span_zero_singleton k
      rw [hz]
      exact finrank_bot k (V ⧸ LinearMap.range f)
    next hv => exact finrank_span_singleton hv
  rw [← line_rank, fixed_cokernel_dimension f]
  exact (k ∙ v).finrank_quotient_add_finrank

end Syxtek.CohenLenstra.InertiaForm
