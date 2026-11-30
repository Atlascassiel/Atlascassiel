import CohenLenstra.PrimeSurplusExact
import CohenLenstra.ClassNumberContent

/-! Class-number gcd tests in the exact imaginary quadratic field sample. -/

namespace Syxtek.CohenLenstra.ClassContent

open CohenLenstraHeuristics
open scoped Classical NumberField

abbrev Field (X : ℕ) := ↥(imagQuadRadicandsUpTo X)

local instance {X : ℕ} (d : Field X) : Fact (Squarefree (d : ℤ)) :=
  ⟨(Finset.mem_filter.mp d.property).2.1⟩

local instance {X : ℕ} (d : Field X) : Fact ((d : ℤ) ≠ 1) := by
  have neg := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
  exact ⟨by omega⟩

noncomputable def classNumber {X : ℕ} (d : Field X) : ℕ :=
  Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))

/-- The witnesses have the very Sylow predicate from the upstream theorem. -/
theorem exact_trivial_sylow_from_power_content {X k p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (fields : Finset (Field X)) (bound : fields.gcd classNumber ∣ 2^k) :
    ∃ d ∈ fields, HasQuadPSylowIso p Unit (d : ℤ) := by
  by_contra! none
  have common : p ∣ fields.gcd classNumber := Finset.dvd_gcd (by
    intro d hd
    by_contra avoids
    exact none d hd ((trivial_sylow_iff_prime_not_dvd p (d : ℤ)).mpr avoids))
  have pd : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (common.trans bound)
  exact hp (((Nat.dvd_prime Nat.prime_two).mp pd).resolve_left (Fact.out : p.Prime).ne_one)

/-- The exact gcd guarantees a field attaining the asserted 2-primary order. -/
theorem exists_minimal_two_part {D : Type*} (fields : Finset D) (h : D → ℕ) {k : ℕ}
    (content : fields.gcd h = 2^k) :
    ∃ d ∈ fields, 2^k ∣ h d ∧ ¬ 2^(k+1) ∣ h d := by
  have each : ∀ d ∈ fields, 2^k ∣ h d := by
    simpa only [← content] using (Finset.dvd_gcd_iff.mp (dvd_refl (fields.gcd h)))
  by_contra! all
  have higher : 2^(k+1) ∣ fields.gcd h := Finset.dvd_gcd (fun d hd => all d hd (each d hd))
  rw [content, pow_succ] at higher
  have pos : 0 < 2^k := by positivity
  have leq := Nat.le_of_dvd pos higher
  omega

end Syxtek.CohenLenstra.ClassContent
