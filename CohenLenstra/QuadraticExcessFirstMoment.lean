import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2
import KroneckerArithmetic
import HalfPeriodMoment

/-!
# Dirichlet's weighted class number formula implies the registered first hypothesis

The sole arithmetic hypothesis is the classical signed first moment. The
finite argument uses the exact character expression in the registered file.
-/

namespace CohenLenstraWork.QuadraticExcessFirstMoment

open CohenLenstraWork.KroneckerArithmetic CohenLenstraWork.HalfPeriodMoment NumberField
open scoped Classical BigOperators NumberField

/-- The three possible shapes of a negative fundamental discriminant. -/
theorem conductor_cases (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    (∃ s : ℕ, s % 4 = 3 ∧ quadFundDisc d = -(s : ℤ)) ∨
    (∃ s : ℕ, s % 4 = 1 ∧ quadFundDisc d = -4*(s : ℤ)) ∨
    (∃ s : ℕ, Odd s ∧ quadFundDisc d = -8*(s : ℤ)) := by
  let n := d.natAbs
  have hn : (n : ℤ) = -d := (Int.natCast_natAbs d).trans (abs_of_neg hd)
  have h4 : ¬4 ∣ n :=
    Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hs) 2 Nat.prime_two
  by_cases h : d % 4 = 1
  · left
    exact ⟨n, by omega, by rw [quadFundDisc, if_pos h]; omega⟩
  · rw [quadFundDisc, if_neg h]
    by_cases ho : n % 2 = 1
    · exact Or.inr (Or.inl ⟨n, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨n/2, Nat.odd_iff.mpr (by omega), by omega⟩)

private theorem even_case (D : ℤ) (k : ℕ) (hq : D.natAbs = 2*k)
    (h2 : atTwo D = 0) (shift : ∀ n, symbol D (n+k) = -symbol D n) :
    (D.natAbs : ℤ) * excess D.natAbs (symbol D) =
      (atTwo D - 2) * firstMoment D.natAbs (symbol D) := by
  rw [hq, h2, zero_sub]
  exact even_half_moment k (symbol D) (by simp [symbol]) shift

/-- Unconditional finite identity for every radicand in the exact registry. -/
theorem registered_symbol_moment (d : ℤ) (hs : Squarefree d) (hd : d < 0) :
    let D := quadFundDisc d
    (D.natAbs : ℤ) * excess D.natAbs (symbol D) =
      (atTwo D - 2) * firstMoment D.natAbs (symbol D) := by
  dsimp only
  rcases conductor_cases d hs hd with ⟨s, hs, hD⟩ | ⟨s, hs, hD⟩ | ⟨s, hs, hD⟩
  · rw [hD, Int.natAbs_neg, Int.natAbs_natCast]
    have hq : 2*(s/2)+1 = s := by omega
    have unit : atTwo (-(s : ℤ)) * atTwo (-(s : ℤ)) = 1 := by
      unfold atTwo
      split_ifs <;> omega
    have ref : ∀ n, n ≤ 2*(s/2)+1 →
        symbol (-(s : ℤ)) (2*(s/2)+1-n) = -symbol (-(s : ℤ)) n := by
      rw [hq]
      exact fun n hn ↦ odd_reflect s n hs hn
    simpa only [hq] using odd_half_moment (s/2) (symbol (-(s : ℤ)))
      (atTwo (-(s : ℤ))) unit ref (fun n ↦ odd_double s n hs)
  · rw [hD]
    apply even_case _ (2*s) _ _ (fun n ↦ four_half_shift s n hs)
    · simp [Int.natAbs_mul]
      omega
    · exact if_pos (show (-4*(s : ℤ)) % 2 = 0 by omega)
  · rw [hD]
    apply even_case _ (4*s) _ _ (fun n ↦ eight_half_shift s n hs)
    · simp [Int.natAbs_mul]
      omega
    · exact if_pos (show (-8*(s : ℤ)) % 2 = 0 by omega)

def rootsFactor (d : ℤ) : ℤ :=
  if d = -1 then 4 else if d = -3 then 6 else 2

def registeredFactor (d : ℤ) : ℕ :=
  if d = -1 ∨ d = -3 then 1 else if quadFundDisc d % 2 = 0 then 2
  else if quadFundDisc d % 8 = 1 then 1 else 3

private theorem factors (d : ℤ) :
    rootsFactor d * (registeredFactor d : ℤ) = 2 * (2 - atTwo (quadFundDisc d)) := by
  by_cases h1 : d = -1
  · subst d
    decide
  by_cases h3 : d = -3
  · subst d
    decide
  simp only [rootsFactor, registeredFactor, atTwo, h1, h3, false_or, if_false]
  split_ifs <;> norm_num

/-- Dirichlet's signed first-moment formula with the exact class group in
the site statement. Its proof is the remaining classical arithmetic input. -/
def WeightedClassNumberFormula : Prop :=
  ∀ (d : ℤ) (hs : Squarefree d) (hd : d < 0),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨by omega⟩
    let D := quadFundDisc d
    rootsFactor d * firstMoment D.natAbs (symbol D) =
      -2 * (D.natAbs : ℤ) * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) : ℤ)

/-- The weighted formula alone gives the exact registered H1. -/
theorem registered_h1 (weighted : WeightedClassNumberFormula) :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 := by
  intro d hs hd
  let _ : Fact (Squarefree d) := ⟨hs⟩
  let _ : Fact (d ≠ 1) := ⟨by omega⟩
  let D := quadFundDisc d
  let q := D.natAbs
  let E := excess q (symbol D)
  let S := firstMoment q (symbol D)
  let h := Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))
  have finite : (q : ℤ)*E = (atTwo D-2)*S := registered_symbol_moment d hs hd
  have analytic : rootsFactor d*S = -2*(q : ℤ)*(h : ℤ) := weighted d hs hd
  have Dneg : D < 0 := by dsimp [D, quadFundDisc]; split_ifs <;> omega
  have qne : (q : ℤ) ≠ 0 := by
    exact_mod_cast (Int.natAbs_pos.mpr Dneg.ne).ne'
  have large : (q : ℤ) * (rootsFactor d*E) =
      (q : ℤ) * (rootsFactor d*((registeredFactor d : ℤ)*(h : ℤ))) := by
    calc
      _ = rootsFactor d * ((q : ℤ)*E) := by ring
      _ = (atTwo D-2) * (rootsFactor d*S) := by rw [finite]; ring
      _ = (q : ℤ) * ((2*(2-atTwo D))*(h : ℤ)) := by rw [analytic]; ring
      _ = _ := by rw [← factors d]; ring
  have wne : rootsFactor d ≠ 0 := by unfold rootsFactor; split_ifs <;> decide
  have e : E = (registeredFactor d : ℤ)*(h : ℤ) :=
    mul_left_cancel₀ wne (mul_left_cancel₀ qne large)
  have natE : E.natAbs = registeredFactor d * h := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs e
  simpa only [E, excess, symbol, Nat.add_one_ne_zero, if_false, atTwo, q, D,
    registeredFactor, h] using natE

/-- The magnitude is sufficient because the registered statement takes
the absolute value of the half-period character sum. -/
def AbsoluteClassNumberFormula : Prop :=
  ∀ (d : ℤ) (hs : Squarefree d) (hd : d < 0),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨by omega⟩
    let D := quadFundDisc d
    rootsFactor d * ((firstMoment D.natAbs (symbol D)).natAbs : ℤ) =
      2 * (D.natAbs : ℤ) * (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) : ℤ)

private theorem cancel_factors {q w c k E S h : ℤ} (hq : q ≠ 0) (hw : w ≠ 0)
    (hk : k ≠ 0) (finite : q*E = k*S) (factor : w*c = 2*k) :
    w*S = 2*q*h ↔ E = c*h := by
  constructor
  · intro hs
    apply mul_left_cancel₀ hw
    apply mul_left_cancel₀ hq
    calc
      q * (w*E) = w*(q*E) := by ring
      _ = k*(w*S) := by rw [finite]; ring
      _ = q*((2*k)*h) := by rw [hs]; ring
      _ = q*(w*(c*h)) := by rw [← factor]; ring
  · intro he
    apply mul_left_cancel₀ hk
    calc
      k * (w*S) = w*(k*S) := by ring
      _ = q*((w*c)*h) := by rw [← finite, he]; ring
      _ = k*(2*q*h) := by rw [factor]; ring

private theorem absolute_at (d : ℤ) (hs : Squarefree d) (hd : d < 0) (h : ℕ) :
    let D := quadFundDisc d
    rootsFactor d * ((firstMoment D.natAbs (symbol D)).natAbs : ℤ) = 2*(D.natAbs : ℤ)*h ↔
      (excess D.natAbs (symbol D)).natAbs = registeredFactor d * h := by
  dsimp only
  let D := quadFundDisc d
  have Dneg : D < 0 := by dsimp [D, quadFundDisc]; split_ifs <;> omega
  have qpos : (0 : ℤ) < D.natAbs := by exact_mod_cast Int.natAbs_pos.mpr Dneg.ne
  have kpos : 0 < 2 - atTwo D := by unfold atTwo; split_ifs <;> decide
  have wne : rootsFactor d ≠ 0 := by unfold rootsFactor; split_ifs <;> decide
  have finite := registered_symbol_moment d hs hd
  change (D.natAbs : ℤ) * excess D.natAbs (symbol D) =
    (atTwo D-2) * firstMoment D.natAbs (symbol D) at finite
  have af : (D.natAbs : ℤ) * ((excess D.natAbs (symbol D)).natAbs : ℤ) =
      (2-atTwo D) * ((firstMoment D.natAbs (symbol D)).natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs, abs_mul, abs_of_neg Dneg,
      abs_neg, abs_abs, abs_of_nonpos (show atTwo D - 2 ≤ 0 by omega), neg_sub] using
      congrArg (fun z : ℤ ↦ |z|) finite
  have bridge := cancel_factors (h := (h : ℤ)) qpos.ne' wne kpos.ne' af (factors d)
  exact_mod_cast bridge

/-- The exact registered first hypothesis is equivalent to the unsigned
class number first moment. An analytic proof may use the norm of a Gauss sum. -/
theorem registered_h1_iff_absolute :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R2.H1 ↔
      AbsoluteClassNumberFormula := by
  constructor <;> intro term d hs hd <;>
    let _ : Fact (Squarefree d) := ⟨hs⟩ <;>
    let _ : Fact (d ≠ 1) := ⟨by omega⟩
  · apply (absolute_at d hs hd _).mpr
    simpa only [excess, symbol, Nat.add_one_ne_zero, if_false, atTwo, registeredFactor] using term d hs hd
  · have result := (absolute_at d hs hd _).mp (term d hs hd)
    simpa only [excess, symbol, Nat.add_one_ne_zero, if_false, atTwo, registeredFactor] using result

end CohenLenstraWork.QuadraticExcessFirstMoment
