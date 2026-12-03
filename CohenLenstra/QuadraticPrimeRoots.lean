import QuadraticIntegerBasis
import QuadraticRootLifting
import KroneckerArithmetic

/-!
# All prime-power root counts for a quadratic field

The sign is the exact integer character in the registered quadratic
excess. Ramified primes, including two, have one root modulo the prime
and no roots from the second level onward.
-/

namespace CohenLenstraWork.QuadraticCongruence

open NumberField CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.KroneckerArithmetic

theorem generator_discriminant (d : ℤ) : U d ^ 2 - 4*V d = quadFundDisc d := by
  by_cases h : d%4=1
  · simp only [U,V,quadFundDisc,h,if_true,one_pow]
    omega
  · simp [U,V,quadFundDisc,h]

theorem odd_prime_symbol (D : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    symbol D p = legendreSym p D := by
  have prime := (Fact.out : p.Prime)
  have nd : ¬2 ∣ p := fun h ↦ by rcases (Nat.dvd_prime prime).mp h with ha|ha <;> omega
  simp [symbol,prime.ne_zero,Nat.factorization_eq_zero_of_not_dvd nd,jacobiSym.legendreSym.to_jacobiSym]

theorem symbol_at_two (D : ℤ) : symbol D 2 = atTwo D := by
  simp [symbol,Nat.Prime.factorization Nat.prime_two]

private theorem count_two (u v : ℤ) : (rootCount u v 2 : ℤ) =
    (if 2 ∣ v then 1 else 0) + (if 2 ∣ 1+u+v then 1 else 0) := by
  classical
  rw [rootCount,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_two]
  simp [value]

theorem field_roots_prime (d : ℤ) (p : ℕ) [Fact p.Prime] :
    (rootCount (U d) (V d) p : ℤ) = 1 + symbol (quadFundDisc d) p := by
  by_cases hp : p = 2
  · subst p
    rw [count_two,symbol_at_two]
    unfold U V quadFundDisc atTwo
    split_ifs <;> omega
  · rw [root_count_odd_prime (U d) (V d) _ hp,generator_discriminant,odd_prime_symbol _ _ hp]

theorem symbol_zero_iff (D : ℤ) (p : ℕ) [Fact p.Prime] :
    symbol D p = 0 ↔ (p : ℤ) ∣ D := by
  by_cases hp : p = 2
  · subst p
    change symbol D 2 = 0 ↔ (2 : ℤ) ∣ D
    rw [symbol_at_two,atTwo,Int.dvd_iff_emod_eq_zero]
    split_ifs <;> simp_all
  · rw [odd_prime_symbol _ _ hp,legendreSym.eq_zero_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem unramified_sign (D : ℤ) (p : ℕ) [Fact p.Prime] (h : ¬(p : ℤ) ∣ D) :
    symbol D p = 1 ∨ symbol D p = -1 := by
  by_cases hp : p = 2
  · subst p
    rw [symbol_at_two,atTwo]
    split_ifs <;> omega
  · rw [odd_prime_symbol _ _ hp]
    exact legendreSym.eq_one_or_neg_one _ (fun hz ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hz))

private theorem no_square_ramified_root (u v t : ℤ) (p : ℕ) [Fact p.Prime]
    (ram : (p : ℤ) ∣ u^2-4*v) (sq : ¬(p : ℤ)^2 ∣ u^2-4*v) :
    ¬(p : ℤ)^2 ∣ value u v t := by
  intro bad
  have pval := (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans bad
  have id := square_discriminant u v t
  change (2*t+u)^2-(u^2-4*v) = 4*value u v t at id
  have derivative : (p : ℤ) ∣ 2*t+u := by
    apply (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_of_dvd_pow (n := 2)
    rw [show (2*t+u)^2 = (u^2-4*v)+4*value u v t by linarith only [id]]
    exact dvd_add ram (pval.mul_left 4)
  apply sq
  rw [show u^2-4*v = (2*t+u)^2-4*value u v t by linarith only [id]]
  exact dvd_sub (pow_dvd_pow_of_dvd derivative 2) (bad.mul_left 4)

private theorem no_odd_prime_square (d : ℤ) (hs : Squarefree d) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) : ¬(p : ℤ)^2 ∣ quadFundDisc d := by
  have prime := (Fact.out : p.Prime)
  have sf : ¬p^2 ∣ d.natAbs := by
    simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hs) p prime
  intro bad
  have hnat : p^2 ∣ (quadFundDisc d).natAbs := by
    exact_mod_cast (Int.dvd_natAbs.mpr bad)
  unfold quadFundDisc at hnat
  split_ifs at hnat
  · exact sf hnat
  · have nd : ¬p ∣ 2 := fun h ↦ ((Nat.dvd_prime Nat.prime_two).mp h).elim prime.ne_one hp
    have cop := prime.coprime_iff_not_dvd.mpr nd
    have cop4 : (p^2).Coprime 4 := cop.pow 2 2
    apply sf
    apply cop4.dvd_of_dvd_mul_left
    norm_num [Int.natAbs_mul] at hnat
    exact hnat

private theorem no_even_discriminant_root_mod_four (d : ℤ) (hs : Squarefree d)
    (hd : d%4 ≠ 1) (t : ℤ) : ¬4 ∣ value (U d) (V d) t := by
  have h4 : ¬4 ∣ d := fun h ↦ by
    have bad := hs 2 (show (2 : ℤ)*2 ∣ d from h)
    norm_num [Int.isUnit_iff] at bad
  simp [U,V,hd,value]
  have sq : t^2%4=0 ∨ t^2%4=1 := by
    rw [pow_two,Int.mul_emod]
    rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h <;> rw [h] <;> decide
  intro hp
  have same : t^2 % 4 = d%4 := by omega
  omega

theorem field_roots_ramified (d : ℤ) (hs : Squarefree d) (p : ℕ) [Fact p.Prime]
    (ram : (p : ℤ) ∣ quadFundDisc d) (k : ℕ) :
    rootCount (U d) (V d) (p^(k+2)) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun x ↦ ?_⟩
  have div : (p : ℤ)^2 ∣ ((p^(k+2) : ℕ) : ℤ) := by
    exact_mod_cast pow_dvd_pow p (by omega : 2 ≤ k+2)
  have bad := div.trans x.property
  by_cases hp : p = 2
  · subst p
    have hd : d%4 ≠ 1 := by intro h; rw [quadFundDisc,if_pos h] at ram; omega
    exact no_even_discriminant_root_mod_four _ hs hd _ (by norm_num at bad; exact bad)
  · have ram' : (p : ℤ) ∣ U d^2-4*V d := generator_discriminant d ▸ ram
    have sq : ¬(p : ℤ)^2 ∣ U d^2-4*V d := generator_discriminant d ▸ no_odd_prime_square d hs p hp
    exact no_square_ramified_root _ _ _ _ ram' sq bad

/-- At every prime and every positive exponent, the root count is
(1+χ(p)) χ(p)^k. This includes the zero values of χ at ramified primes. -/
theorem field_roots_prime_power (d : ℤ) (hs : Squarefree d) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (rootCount (U d) (V d) (p^(k+1)) : ℤ) =
      (1+symbol (quadFundDisc d) p) * (symbol (quadFundDisc d) p)^k := by
  by_cases ram : (p : ℤ) ∣ quadFundDisc d
  · have zero := (symbol_zero_iff _ p).mpr ram
    cases k with
    | zero => simpa using field_roots_prime d p
    | succ k => simp [zero,field_roots_ramified _ hs _ ram k]
  · rw [root_count_unramified_power _ _ p (by rwa [generator_discriminant]) k,field_roots_prime]
    rcases unramified_sign _ p ram with h|h <;> simp [h]

end CohenLenstraWork.QuadraticCongruence
