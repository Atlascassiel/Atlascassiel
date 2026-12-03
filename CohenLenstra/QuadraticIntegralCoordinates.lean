import FormalConjectures.Wikipedia.CohenLenstraHeuristics
import Mathlib

/-!
# Integral coordinates in the registered imaginary quadratic field

The trace and norm are rational integers. Squarefreeness then bounds the
denominators of both coordinates, and reduction modulo four determines
which quadratic integral basis is needed.
-/

namespace CohenLenstraWork.QuadraticIntegralCoordinates

abbrev K (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

/-- If d is squarefree and d x² is a rational integer, the denominator of
x is one. -/
theorem denominator_one (d : ℤ) (hd : Squarefree d) (x : ℚ) (k : ℤ)
    (h : (d : ℚ)*x^2 = k) : x.den = 1 := by
  have identity : d*x.num^2 = k*(x.den : ℤ)^2 := by
    exact_mod_cast (show (d : ℚ)*(x.num : ℚ)^2 = (k : ℚ)*(x.den : ℚ)^2 by
      rw [← x.mul_den_eq_num, ← h]
      ring)
  have nat_eq := congrArg Int.natAbs identity
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at nat_eq
  have cop := (x.reduced.symm.pow_left 2).pow_right 2
  have dvd : x.den^2 ∣ d.natAbs*x.num.natAbs^2 :=
    ⟨k.natAbs,nat_eq.trans (Nat.mul_comm _ _)⟩
  have hdvd := cop.dvd_of_dvd_mul_right dvd
  exact Nat.isUnit_iff.mp (Int.squarefree_natAbs.mpr hd x.den (by simpa [pow_two] using hdvd))

private theorem square_mod_four (a : ℤ) : a^2 % 4 = a%2 := by
  rw [pow_two,Int.mul_emod]
  have h0 := Int.emod_nonneg a (show (4 : ℤ) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 4 by decide)
  rcases (show a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num <;> omega

private theorem parities (d m k N : ℤ) (hs : Squarefree d)
    (eqn : m^2-d*k^2=4*N) :
    (d%4=1 → m%2=k%2) ∧ (d%4≠1 → m%2=0 ∧ k%2=0) := by
  have four : ¬4 ∣ d := by
    intro h
    have bad := hs 2 (show (2 : ℤ)*2 ∣ d from h)
    norm_num [Int.isUnit_iff] at bad
  have congr := congrArg (fun z : ℤ ↦ z%4) eqn
  change (m^2-d*k^2)%4 = (4*N)%4 at congr
  rw [Int.sub_emod,Int.mul_emod d, square_mod_four, square_mod_four] at congr
  have hm : 0 ≤ m%2 ∧ m%2<2 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hk : 0 ≤ k%2 ∧ k%2<2 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  rcases (show m%2=0 ∨ m%2=1 by omega) with hm0|hm0 <;>
    rcases (show k%2=0 ∨ k%2=1 by omega) with hk0|hk0 <;>
    simp_all <;> omega

/-- Trace and norm of an integral element lie in ℤ. The proof uses
conjugation in the very quadratic algebra that appears in the registry. -/
theorem trace_norm_integers (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (z : K d) (hz : IsIntegral ℤ z) :
    ∃ m N : ℤ, 2*z.re = (m : ℚ) ∧ z.re^2-(d : ℚ)*z.im^2 = (N : ℚ) := by
  have star_integral : IsIntegral ℤ (star z) := IsIntegral.map (starRingEnd (K d)).toIntAlgHom hz
  have trace_integral : IsIntegral ℤ (QuadraticAlgebra.trace z) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ (K d)).injective).mp
    have sum := hz.add star_integral
    rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star z] at sum
    apply (congrArg (fun x : K d ↦ IsIntegral ℤ x) ?_).mpr sum
    exact DFunLike.congr_fun (RingHom.ext_rat _ _) _
  have norm_integral : IsIntegral ℤ z.norm := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ (K d)).injective).mp
    have product := hz.mul star_integral
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star z] at product
    apply (congrArg (fun x : K d ↦ IsIntegral ℤ x) ?_).mpr product
    exact DFunLike.congr_fun (RingHom.ext_rat _ _) _
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral trace_integral
  obtain ⟨N,hN⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral norm_integral
  refine ⟨m,N,?_,?_⟩
  · simpa [QuadraticAlgebra.trace_def] using hm.symm
  · simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using hN.symm

/-- The coordinates of every integral element are integer combinations
of 1 and either (1+√d)/2 or √d, as determined by d modulo four. -/
theorem coordinates (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (z : K d) (hz : IsIntegral ℤ z) :
    if d%4=1 then ∃ i j : ℤ, z.re = i+(j : ℚ)/2 ∧ z.im = (j : ℚ)/2
    else ∃ i j : ℤ, z.re = (i : ℚ) ∧ z.im = (j : ℚ) := by
  obtain ⟨m,N,hm,hN⟩ := trace_norm_integers d z hz
  let k := (2*z.im).num
  have relation : (d : ℚ)*(2*z.im)^2 = ((m^2-4*N : ℤ) : ℚ) := by
    push_cast
    rw [← hm,← hN]
    ring
  have den := denominator_one d Fact.out (2*z.im) (m^2-4*N) relation
  have hk : (k : ℚ) = 2*z.im := (Rat.den_eq_one_iff _).mp den
  have eqn : m^2-d*k^2=4*N := by
    exact_mod_cast (show (m : ℚ)^2-(d : ℚ)*(k : ℚ)^2=4*(N : ℚ) by
      rw [hk,← hm,← hN]
      ring)
  have parity := parities d m k N Fact.out eqn
  split_ifs with h
  · have hm2 := parity.1 h
    have hi : 2*((m-k)/2)=m-k := by omega
    have hiq : (2 : ℚ)*(((m-k)/2 : ℤ) : ℚ)=(m : ℚ)-(k : ℚ) := by exact_mod_cast hi
    exact ⟨(m-k)/2,k,by linarith,by linarith⟩
  · obtain ⟨pm,pk⟩ := parity.2 h
    have mi : 2*(m/2) = m := by omega
    have ki : 2*(k/2) = k := by omega
    have mq : (2 : ℚ)*((m/2 : ℤ) : ℚ) = (m : ℚ) := by exact_mod_cast mi
    have kq : (2 : ℚ)*((k/2 : ℤ) : ℚ) = (k : ℚ) := by exact_mod_cast ki
    exact ⟨m/2,k/2,by linarith,by linarith⟩

end CohenLenstraWork.QuadraticIntegralCoordinates
