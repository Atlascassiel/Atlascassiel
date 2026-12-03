import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The class number residue for the quadratic algebra in the conjecture

The field signature and regulator are proved from the negative radicand.
The Dirichlet L-value corollary takes the quadratic zeta factorization on
the real interval above one as its hypothesis.
-/

namespace CohenLenstraWork.ImaginaryQuadraticResidue

open NumberField NumberField.InfinitePlace Filter
open scoped Classical NumberField Topology

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

/-- The exact quadratic algebra used by the registry. -/
abbrev K := QuadraticAlgebra ℚ (d : ℚ) 0

theorem totally_complex (hd : d < 0) : IsTotallyComplex (K d) := by
  constructor
  intro v
  apply not_isReal_iff_isComplex.mp
  intro hr
  let φ := v.embedding_of_isReal hr
  let x : K d := QuadraticAlgebra.omega
  have hx : x*x = (d : K d) := by
    simpa only [x, map_zero, zero_mul, add_zero, map_intCast] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := ℚ) (a := (d : ℚ)) (b := 0))
  have hs := congrArg φ hx
  change φ (x*x) = φ (d : K d) at hs
  rw [map_mul, map_intCast] at hs
  have neg : (d : ℝ) < 0 := by exact_mod_cast hd
  nlinarith [sq_nonneg (φ x)]

theorem signature (hd : d < 0) :
    nrRealPlaces (K d) = 0 ∧ nrComplexPlaces (K d) = 1 := by
  let := totally_complex d hd
  have deg := IsTotallyComplex.finrank (K d)
  rw [show Module.finrank ℚ (K d) = 2 from
    QuadraticAlgebra.finrank_eq_two (R := ℚ) (a := (d : ℚ)) (b := 0)] at deg
  exact ⟨IsTotallyComplex.nrRealPlaces_eq_zero _, by omega⟩

theorem unit_rank (hd : d < 0) : Units.rank (K d) = 0 := by
  obtain ⟨hr, hc⟩ := signature d hd
  simp only [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]

theorem regulator_one (hd : d < 0) : Units.regulator (K d) = 1 := by
  classical
  have rank0 := unit_rank d hd
  have det0 {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin (Units.rank (K d)) ≃ ι)
      (M : Matrix ι ι ℝ) : |M.det| = 1 := by
    let _ : IsEmpty ι := ⟨fun i ↦ by have := (e.symm i).isLt; omega⟩
    simp
  rw [Units.regulator_eq_det']
  exact det0 (Units.equivFinRank (K d)) _

/-- The analytic residue with exactly the class group in the conjecture. -/
theorem residue (hd : d < 0) :
    dedekindZeta_residue (K d) =
      (2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) := by
  obtain ⟨hr, hc⟩ := signature d hd
  simp [dedekindZeta_residue_def, hr, hc, regulator_one d hd, classNumber,
    Nat.card_eq_fintype_card]

/-- Taking the residue in a factorization on the real ray needs no
analytic continuation of the Dedekind zeta function. -/
theorem lvalue_of_factorization (F : Type*) [Field F] [NumberField F]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (factor : ∀ s : ℝ, 1 < s →
      dedekindZeta F s = riemannZeta s * χ.LFunction s) :
    χ.LFunction 1 = (dedekindZeta_residue F : ℂ) := by
  have coe_one : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have punctured : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨coe_one, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact show (s : ℂ) ≠ 1 by exact_mod_cast (show (1 : ℝ) < s from hs).ne'
  have rz := riemannZeta_residue_one.comp punctured
  have atone := ((DirichletCharacter.differentiable_LFunction hne 1).continuousAt.tendsto).comp coe_one
  have limit : Tendsto (fun s : ℝ ↦ ((s : ℂ)-1)*dedekindZeta F s)
      (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have product := rz.mul atone
    rw [one_mul] at product
    apply product.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, factor s hs, mul_assoc]
  apply tendsto_nhds_unique limit
  simpa using tendsto_sub_one_mul_dedekindZeta_nhdsGT F

/-- Counting ideals of each positive norm by the quadratic divisor sum gives
the complete zeta factorization on the half-plane of absolute convergence. -/
theorem factorization_of_counts (F : Type*) [Field F] [NumberField F]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (counts : ∀ n : ℕ, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ) =
        ∑ a ∈ n.divisors, χ a) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta F s = riemannZeta s * χ.LFunction s := by
  unfold dedekindZeta
  rw [← LSeries_one_eq_riemannZeta hs, DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)]
  apply LSeries_congr
  intro n hn
  rw [counts n hn, LSeries.convolution_def]
  symm
  simpa using (Nat.sum_divisorsAntidiagonal' (n := n)
    (fun (_ : ℕ) (a : ℕ) ↦ χ (a : ZMod N)))

/-- For the registered field, the finite ideal counts determine L(1,χ) in
terms of the literal class-group cardinality. -/
theorem lvalue_of_counts (hd : d < 0) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (counts : ∀ n : ℕ, n ≠ 0 →
      (Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = n} : ℂ) =
        ∑ a ∈ n.divisors, χ a) :
    χ.LFunction 1 = ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
        (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  rw [← residue d hd]
  exact lvalue_of_factorization _ χ hne (fun _ hs ↦ factorization_of_counts _ χ counts hs)

end CohenLenstraWork.ImaginaryQuadraticResidue
