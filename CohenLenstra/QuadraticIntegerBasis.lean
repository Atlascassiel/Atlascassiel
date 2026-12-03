import QuadraticIntegralCoordinates
import QuadraticIdealParameters
import ImaginaryQuadraticResidue

/-!
# A concrete integral basis for the registry’s quadratic field

The quadratic order with its integral generator maps isomorphically onto
the full ring of integers of the field appearing in the conjecture.
-/

namespace CohenLenstraWork.QuadraticIntegralCoordinates

open NumberField CohenLenstraWork.QuadraticIdealLattice
open scoped NumberField

def U (d : ℤ) : ℤ := if d%4=1 then 1 else 0

def V (d : ℤ) : ℤ := if d%4=1 then (1-d)/4 else -d

abbrev A (d : ℤ) := Order (U d) (V d)

/-- Send the integral generator to (1+√d)/2 or √d. -/
def basisMap (d : ℤ) : A d →+* K d where
  toFun z := if d%4=1 then ⟨(z.re : ℚ)+(z.im : ℚ)/2,(z.im : ℚ)/2⟩
    else ⟨(z.re : ℚ),(z.im : ℚ)⟩
  map_zero' := by split_ifs <;> ext <;> simp
  map_one' := by
    change (if d%4=1 then (⟨(1 : ℚ)+0/2,0/2⟩ : K d) else ⟨1,0⟩) = ⟨1,0⟩
    split_ifs <;> norm_num
  map_add' := by
    intro z w
    split_ifs <;> ext <;> simp <;> ring
  map_mul' := by
    intro z w
    by_cases h : d%4=1
    · have iv : 4*((1-d)/4) = 1-d := by omega
      have qv : (((1-d)/4 : ℤ) : ℚ) = (1-(d : ℚ))/4 := by
        have casted : (4 : ℚ)*(((1-d)/4 : ℤ) : ℚ) = 1-(d : ℚ) := by exact_mod_cast iv
        linarith
      apply QuadraticAlgebra.ext <;> simp [h, U, V, qv] <;> ring
    · apply QuadraticAlgebra.ext <;> simp [h, U, V]

theorem basisMap_injective (d : ℤ) : Function.Injective (basisMap d) := by
  intro z w eqn
  have hr := congrArg QuadraticAlgebra.re eqn
  have hi := congrArg QuadraticAlgebra.im eqn
  by_cases h : d%4=1
  · simp only [basisMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, if_pos h] at hr hi
    apply QuadraticAlgebra.ext
    · exact_mod_cast (show (z.re : ℚ) = (w.re : ℚ) by linarith)
    · exact_mod_cast (show (z.im : ℚ) = (w.im : ℚ) by linarith)
  · simp only [basisMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, if_neg h] at hr hi
    exact QuadraticAlgebra.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

theorem integral_iff_in_range (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (z : K d) :
    IsIntegral ℤ z ↔ z ∈ Set.range (basisMap d) := by
  constructor
  · intro hz
    have coord := coordinates d z hz
    by_cases h : d%4=1
    · rw [if_pos h] at coord
      obtain ⟨i,j,hr,hi⟩ := coord
      exact ⟨⟨i,j⟩,QuadraticAlgebra.ext (by simpa [basisMap,h] using hr.symm)
        (by simpa [basisMap,h] using hi.symm)⟩
    · rw [if_neg h] at coord
      obtain ⟨i,j,hr,hi⟩ := coord
      exact ⟨⟨i,j⟩,QuadraticAlgebra.ext (by simpa [basisMap,h] using hr.symm)
        (by simpa [basisMap,h] using hi.symm)⟩
  · rintro ⟨x,rfl⟩
    exact IsIntegral.map (basisMap d).toIntAlgHom (IsIntegral.of_finite ℤ x)

def integerMap (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] : A d →+* 𝓞 (K d) where
  toFun x := ⟨basisMap d x,(integral_iff_in_range d _).mpr ⟨x,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem integerMap_bijective (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    Function.Bijective (integerMap d) := by
  constructor
  · exact fun _ _ h ↦ basisMap_injective d (congrArg Subtype.val h)
  · intro z
    obtain ⟨x,hx⟩ := (integral_iff_in_range d z.val).mp z.property
    exact ⟨x,Subtype.ext hx⟩

/-- A ring isomorphism onto the full ring of integers used in the site statement. -/
noncomputable def ringOfIntegersEquiv (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    A d ≃+* 𝓞 (K d) := RingEquiv.ofBijective (integerMap d) (integerMap_bijective d)

/-- The exact field’s number of ideals of norm n is the number of triples
of integral quadratic congruence parameters. -/
theorem field_ideal_count (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (n : ℕ) (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = n} =
      Nat.card (Parameters (U d) (V d) n) := by
  let e := ringOfIntegersEquiv d
  let ideals : Ideal (A d) ≃ Ideal (𝓞 (K d)) :=
    { toFun := Ideal.map e.toRingHom
      invFun := Ideal.comap e.toRingHom
      left_inv := fun _ ↦ Ideal.comap_map_of_bijective _ e.bijective
      right_inv := fun I ↦ Ideal.map_comap_of_surjective _ e.surjective I }
  have fiber (I : Ideal (A d)) :
      Nat.card (A d ⧸ I) = n ↔ Ideal.absNorm (ideals I) = n := by
    change Nat.card (A d ⧸ I) = n ↔ Nat.card (𝓞 (K d) ⧸ I.map e.toRingHom) = n
    rw [Nat.card_congr (Ideal.quotientEquiv I (I.map e.toRingHom) e rfl).toEquiv]
  exact (Nat.card_congr (Equiv.subtypeEquiv ideals fiber)).symm.trans
    (ideal_count (U d) (V d) n hn)

/-- Counting roots of integer quadratic congruences now suffices for the
specific field's analytic class number residue. -/
theorem lvalue_of_root_counts (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] (hd : d < 0)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (counts : ∀ n : ℕ, n ≠ 0 →
      (Nat.card (Parameters (U d) (V d) n) : ℂ) = ∑ a ∈ n.divisors, χ a) :
    χ.LFunction 1 = ((2 * Real.pi * (Nat.card (ClassGroup (𝓞 (K d))) : ℝ)) /
      (Units.torsionOrder (K d) * Real.sqrt |(discr (K d) : ℝ)|) : ℝ) := by
  apply CohenLenstraWork.ImaginaryQuadraticResidue.lvalue_of_counts d hd χ hne
  intro n hn
  rw [field_ideal_count d n hn]
  exact counts n hn

end CohenLenstraWork.QuadraticIntegralCoordinates
