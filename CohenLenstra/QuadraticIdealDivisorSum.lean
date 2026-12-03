import QuadraticPrimeIdeals

/-!
# The coefficient formula for all positive ideal norms

Both the lattice count and the divisor sum are multiplicative.
Their prime-power values agree, giving the coefficients of the
exact field in the registered conjecture.
-/

namespace CohenLenstraWork.QuadraticIdealCoefficients

open NumberField CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.KroneckerArithmetic
open scoped NumberField BigOperators

theorem symbol_one (D : ℤ) : symbol D 1 = 1 := by simp [symbol]

theorem symbol_mul (D : ℤ) (m n : ℕ) : symbol D (m*n) = symbol D m * symbol D n := by
  by_cases hm : m=0
  · simp [hm,symbol]
  by_cases hn : n=0
  · simp [hn,symbol]
  have parts : m*n/2^((m*n).factorization 2) =
      (m/2^(m.factorization 2))*(n/2^(n.factorization 2)) := Nat.ordCompl_mul m n 2
  simp only [symbol,Nat.mul_ne_zero hm hn,hm,hn,if_false]
  rw [parts,jacobiSym.mul_right' D (Nat.ordCompl_pos 2 hm).ne' (Nat.ordCompl_pos 2 hn).ne',
    Nat.factorization_mul hm hn,Finsupp.add_apply,pow_add]
  ring

theorem symbol_pow (D : ℤ) (n k : ℕ) : symbol D (n^k) = symbol D n ^ k := by
  induction k with
  | zero => simp [symbol_one]
  | succ k ih => rw [pow_succ,symbol_mul,ih,pow_succ]

private def symbolFunction (D : ℤ) : ArithmeticFunction ℤ := ⟨symbol D,rfl⟩

private theorem symbol_multiplicative (D : ℤ) : (symbolFunction D).IsMultiplicative :=
  ⟨symbol_one D, fun {_ _} _ ↦ symbol_mul D _ _⟩

theorem parameters_divisor_sum (d : ℤ) (hs : Squarefree d) (n : ℕ) (hn : n ≠ 0) :
    (Nat.card (Parameters (U d) (V d) n) : ℤ) =
      ∑ j ∈ n.divisors, symbol (quadFundDisc d) j := by
  let f : ArithmeticFunction ℤ := ↑(rootFunction (U d) (V d) * squareFunction)
  let g : ArithmeticFunction ℤ := ↑ArithmeticFunction.zeta * symbolFunction (quadFundDisc d)
  have hf : f.IsMultiplicative := ((root_multiplicative _ _).mul square_multiplicative).natCast
  have hg : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    (symbol_multiplicative _)
  have expand (m : ℕ) : g m = ∑ j ∈ m.divisors, symbol (quadFundDisc d) j :=
    ArithmeticFunction.coe_zeta_mul_apply
  have eq : f=g := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers f hf g hg).mpr
    intro p k hp
    let _ : Fact p.Prime := ⟨hp⟩
    change ((rootFunction (U d) (V d) * squareFunction) (p^k) : ℤ) = _
    rw [← parameters_convolution _ _ _ (pow_ne_zero _ hp.ne_zero),parameters_prime_power d hs p k]
    rw [expand,Nat.divisors_prime_pow hp]
    simp [symbol_pow]
  calc
    (Nat.card (Parameters (U d) (V d) n) : ℤ) = f n :=
      congrArg Nat.cast (parameters_convolution _ _ n hn)
    _ = g n := congrArg (fun h : ArithmeticFunction ℤ ↦ h n) eq
    _ = _ := expand n

/-- Count ideals in the actual maximal order, including all imprimitive ideals. -/
theorem field_ideals_divisor_sum (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (n : ℕ) (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = n} : ℤ) =
      ∑ j ∈ n.divisors, symbol (quadFundDisc d) j := by
  rw [field_ideal_count d n hn]
  exact parameters_divisor_sum d Fact.out n hn

theorem lvalue_of_registered_character (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (hχ : ∀ j : ℕ, χ j = (symbol (quadFundDisc d) j : ℂ)) :
    χ.LFunction 1 = ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
      (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  apply lvalue_of_root_counts d hd χ hne
  intro n hn
  simpa [hχ] using congrArg (Int.cast (R := ℂ)) (parameters_divisor_sum d Fact.out n hn)

end CohenLenstraWork.QuadraticIdealCoefficients
