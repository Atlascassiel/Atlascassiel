module

public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Integer factorization constraints for two cubic norm equations of the same discriminant. -/

@[expose] public section

namespace Syxtek.CohenLenstra.CommonFactorCollision

/-- A prime dividing the discriminant exactly once cannot divide the ideal congruence twice. -/
theorem ramified_square_obstruction {p D z : ℤ} (hp : Prime p) (hD : ¬p ∣ D) :
    ¬p^2 ∣ z^2 + p*D := by
  rintro ⟨w, hw⟩
  have hz : p ∣ z^2 := ⟨p*w-D, by linear_combination hw⟩
  obtain ⟨v, hv⟩ := hp.dvd_of_dvd_pow hz
  apply hD
  refine ⟨w-v^2, ?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  rw [hv] at hw
  linear_combination hw

/-- At a common odd ramified prime the trace is divisible by its square, and the
imaginary coordinate contains exactly one copy of the prime. -/
theorem ramified_coordinates {p D A x y : ℤ} (hp : Prime p) (h4 : ¬p ∣ 4)
    (hD : ¬p ∣ D) (hA : ¬p ∣ A) (norm : x^2+p*D*y^2=4*(p*A)^3) :
    ∃ w v : ℤ, x=p^2*w ∧ y=p*v ∧ ¬p ∣ v := by
  have hx : p ∣ x^2 := ⟨4*p^2*A^3-D*y^2, by linear_combination norm⟩
  obtain ⟨q, hq⟩ := hp.dvd_of_dvd_pow hx
  rw [hq] at norm
  have h1 : p*q^2+D*y^2=4*p^2*A^3 := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination norm
  have hy : p ∣ D*y^2 := ⟨4*p*A^3-q^2, by linear_combination h1⟩
  obtain ⟨v, hv⟩ := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hy).resolve_left hD)
  rw [hv] at h1
  have h2 : q^2+p*D*v^2=4*p*A^3 := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination h1
  have hq2 : p ∣ q^2 := ⟨4*A^3-D*v^2, by linear_combination h2⟩
  obtain ⟨w, hw⟩ := hp.dvd_of_dvd_pow hq2
  refine ⟨w, v, by rw [hq, hw]; ring, hv, ?_⟩
  rw [hw] at h2
  have h3 : p*w^2+D*v^2=4*A^3 := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination h2
  rintro ⟨c, hc⟩
  have bad : p ∣ 4*A^3 := ⟨w^2+D*p*c^2, by rw [← h3, hc]; ring⟩
  exact hA (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd bad).resolve_left h4))

/-- At an unramified common prime, primitive coordinates in the norm equation are both units. -/
theorem unramified_coordinates {p d a x y : ℤ} (hp : Prime p) (hd : ¬p ∣ d)
    (ha : p ∣ a) (prim : ¬(p ∣ x ∧ p ∣ y)) (norm : x^2+d*y^2=4*a^3) :
    (¬p ∣ x) ∧ (¬p ∣ y) := by
  obtain ⟨b, hb⟩ := ha
  rw [hb] at norm
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := hx
    rw [hv] at norm
    have hy : p ∣ d*y^2 := ⟨4*p^2*b^3-p*v^2, by linear_combination norm⟩
    exact prim ⟨⟨v,hv⟩, hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hy).resolve_left hd)⟩
  · intro hy
    obtain ⟨v, hv⟩ := hy
    rw [hv] at norm
    have hx : p ∣ x^2 := ⟨4*p^2*b^3-d*p*v^2, by linear_combination norm⟩
    exact prim ⟨hp.dvd_of_dvd_pow hx, ⟨v,hv⟩⟩

/-- The full cube of any common norm factor divides the product of the two signed factors. -/
theorem common_norm_cube {q a b x u m n d t : ℤ} (ha : q ∣ a) (hb : q ∣ b)
    (first : x^2+d*(m*t)^2=4*a^3) (second : u^2+d*(n*t)^2=4*b^3) :
    q^3 ∣ (n*x-m*u)*(n*x+m*u) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  rw [hA] at first
  rw [hB] at second
  refine ⟨4*(n^2*A^3-m^2*B^3), ?_⟩
  linear_combination n^2*first - m^2*second

/-- If the sum of two factors is a unit modulo a prime, its whole power goes to one sign. -/
theorem prime_power_orientation {p f g : ℤ} (hp : Prime p) (k : ℕ)
    (unitSum : ¬p ∣ f+g) (product : p^k ∣ f*g) :
    (p^k ∣ f ∧ ¬p ∣ g) ∨ (p^k ∣ g ∧ ¬p ∣ f) := by
  by_cases hf : p ∣ f
  · have hg : ¬p ∣ g := fun h => unitSum (dvd_add hf h)
    exact Or.inl ⟨hp.pow_dvd_of_dvd_mul_right k hg product, hg⟩
  · exact Or.inr ⟨hp.pow_dvd_of_dvd_mul_left k hf product, hf⟩

/-- Extract the signed primitive factors after dividing the two norms by the same integer. -/
theorem normalized_product {r s A B F G x u d m n t : ℤ}
    (hr : r ≠ 0) (hs : s ≠ 0) (minus : n*x-m*u=r^2*s^3*F) (plus : n*x+m*u=r*G)
    (first : x^2+d*(m*t)^2=4*(r*s*A)^3) (second : u^2+d*(n*t)^2=4*(r*s*B)^3) :
    F*G=4*(n^2*A^3-m^2*B^3) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hr hs))
  calc
    (r*s)^3*(F*G) = (r^2*s^3*F)*(r*G) := by ring
    _ = (n*x-m*u)*(n*x+m*u) := by rw [minus, plus]
    _ = (r*s)^3*(4*(n^2*A^3-m^2*B^3)) := by
      linear_combination n^2*first - m^2*second

/-- The two affine residue conditions survive the common-factor rescaling. -/
theorem normalized_congruences {r s A B F x u d m n t : ℤ}
    (hm : IsCoprime m (r*s)) (hn : IsCoprime n (r*s)) (minus : n*x-m*u=r^2*s^3*F)
    (first : x^2+d*(m*t)^2=4*(r*s*A)^3) (second : u^2+d*(n*t)^2=4*(r*s*B)^3) :
    (m ∣ r*s^3*F^2-4*n^2*A^3) ∧ (n ∣ r*s^3*F^2-4*m^2*B^3) := by
  have sq : (n*x-m*u)^2=(r^2*s^3*F)^2 := congrArg (fun z : ℤ => z^2) minus
  constructor
  · apply (hm.pow_right (n := 3)).dvd_of_dvd_mul_left
    refine ⟨m*u^2-2*n*x*u-n^2*d*m*t^2, ?_⟩
    linear_combination n^2*first - sq
  · apply (hn.pow_right (n := 3)).dvd_of_dvd_mul_left
    refine ⟨n*x^2-2*m*x*u-m^2*d*n*t^2, ?_⟩
    linear_combination m^2*second - sq

/-- The relative trace has the full common cube even at a ramified prime. -/
theorem relative_trace_divisibility {r s A F x u m n d t : ℤ}
    (cop : IsCoprime (r*s) m) (ram : r ∣ x) (minus : n*x-m*u=r^2*s^3*F)
    (first : x^2+d*(m*t)^2=4*(r*s*A)^3) :
    (r*s)^3 ∣ x*u+d*m*n*t^2 := by
  obtain ⟨w, hw⟩ := ram
  apply (cop.pow_left (m := 3)).dvd_of_dvd_mul_left
  refine ⟨4*n*A^3-w*F, ?_⟩
  calc
    m*(x*u+d*m*n*t^2) = n*(x^2+d*(m*t)^2)-x*(n*x-m*u) := by ring
    _ = (r*s)^3*(4*n*A^3-w*F) := by rw [first, minus, hw]; ring

/-- Multiplying one generator by the conjugate of the other gives another cubic norm equation. -/
theorem relative_norm_identity {a b x u m n d t : ℤ}
    (first : x^2+d*(m*t)^2=4*a^3) (second : u^2+d*(n*t)^2=4*b^3) :
    (x*u+d*m*n*t^2)^2+d*(t*(n*x-m*u))^2=16*(a*b)^3 := by
  calc
    _ = (x^2+d*(m*t)^2)*(u^2+d*(n*t)^2) := by ring
    _ = _ := by rw [first, second]; ring

end Syxtek.CohenLenstra.CommonFactorCollision


#print axioms Syxtek.CohenLenstra.CommonFactorCollision.ramified_square_obstruction
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.ramified_coordinates
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.unramified_coordinates
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.common_norm_cube
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.prime_power_orientation
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.normalized_product
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.normalized_congruences
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.relative_trace_divisibility
#print axioms Syxtek.CohenLenstra.CommonFactorCollision.relative_norm_identity
