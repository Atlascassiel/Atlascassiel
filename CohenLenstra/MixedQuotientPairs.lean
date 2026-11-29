import CohenLenstra.CyclicPowers
import CohenLenstra.ElementaryQuotients

/-!
# A cyclic prime-power quotient together with an independent prime quotient

Given a cyclic quotient of order p^(j+1), exactly p characters of order
dividing p factor through it. Each other character gives a surjection
onto the product. This describes the first mixed arithmetic estimate.
-/

namespace Syxtek.CohenLenstra

private theorem card_prime_characters_on_cyclic_power (p j : ℕ) [Fact p.Prime] :
    Nat.card (rootsOfUnity (p^(j+1)) ℂ →* rootsOfUnity p ℂ) = p := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let B := rootsOfUnity (p^(j+1)) ℂ
  have hd : p ∣ p^(j+1) := by rw [pow_succ]; exact dvd_mul_left _ _
  let inc := Subgroup.inclusion (rootsOfUnity_le_of_dvd (M := ℂ) hd)
  let e : (powMonoidHom p : B →* B).ker ≃ rootsOfUnity p ℂ :=
    { toFun := fun z => ⟨z.val.val, congrArg (fun b : B => (b : ℂˣ)) z.property⟩
      invFun := fun z => ⟨inc z,Subtype.ext z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_characters_in_roots,Nat.card_congr e,Complex.card_rootsOfUnity]

theorem card_surjections_cyclic_power_times_prime (p j : ℕ) [Fact p.Prime]
    (A : Type*) [CommGroup A] [Finite A] :
    Nat.card {f : A →* rootsOfUnity (p^(j+1)) ℂ × rootsOfUnity p ℂ // Function.Surjective f} =
      (Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker - Nat.card (powMonoidHom (p^j) : A →* A).ker) *
      (Nat.card (powMonoidHom p : A →* A).ker - p) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hc : (Nat.card (rootsOfUnity p ℂ)).Prime := by
    rw [Complex.card_rootsOfUnity]
    exact Fact.out
  rw [card_surjections_prod_prime A _ _ hc, card_surjections_cyclic_prime_power,
    card_prime_characters_on_cyclic_power,card_characters_in_roots]

end Syxtek.CohenLenstra
