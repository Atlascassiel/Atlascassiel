import CohenLenstra.CyclicFactorExtension

/-!
# Lifting one cyclic coordinate of a marked quotient

The remaining target can be any group. A lift of the last cyclic
coordinate preserves surjectivity, and its fiber has size equal to the
source's p-torsion when the original character kills that torsion.
-/

namespace Syxtek.CohenLenstra

private theorem coordinate_onto_criterion {A B : Type*} [Group A] [Group B]
    (p j n : ℕ) [Fact p.Prime] (hn : n = p^j*p)
    (u : A →* B) (χ : A →* rootsOfUnity n ℂ) :
    Function.Surjective (u.prod χ) ↔ Function.Surjective u ∧
      ¬ (∀ x ∈ u.ker, (χ x : ℂˣ)^(p^j) = 1) := by
  subst n
  rw [prod_cyclic_power_onto_iff]
  have key : u.ker ≤ ((rootPower (p^j) p).comp χ).ker ↔
      ∀ x ∈ u.ker, (χ x : ℂˣ)^(p^j) = 1 := by
    exact ⟨fun h x hx => congrArg Subtype.val (h hx),
      fun h x hx => Subtype.ext (h x hx)⟩
  rw [key]

theorem mixed_coordinate_lift_onto_iff {A B : Type*} [Group A] [Group B]
    (p j : ℕ) [Fact p.Prime] (u : A →* B)
    (ψ : A →* rootsOfUnity (p*p^(j+1)) ℂ) :
    Function.Surjective (u.prod ψ) ↔
      Function.Surjective (u.prod ((rootPower p (p^(j+1))).comp ψ)) := by
  rw [coordinate_onto_criterion p (j+1) _ (Nat.mul_comm _ _) u ψ,
    coordinate_onto_criterion p j _ (pow_succ _ _) u _]
  have top (x : A) : (ψ x : ℂˣ)^(p^(j+1)) =
      (((rootPower p (p^(j+1))).comp ψ) x : ℂˣ)^(p^j) := by
    change _ = ((ψ x : ℂˣ)^p)^(p^j)
    exact (congrArg (fun n : ℕ => (ψ x : ℂˣ)^n) (pow_succ' p j)).trans
      (pow_mul _ p (p^j))
  simp only [top]

theorem card_mixed_coordinate_lifts {A B : Type*} [CommGroup A] [Finite A] [Group B]
    (p j : ℕ) [Fact p.Prime] (u : A →* B) (χ : A →* rootsOfUnity (p^(j+1)) ℂ)
    (h : Function.Surjective (u.prod χ)) [Decidable (∀ a : A, a^p = 1 → χ a = 1)] :
    Nat.card {ψ : A →* rootsOfUnity (p*p^(j+1)) ℂ //
      (rootPower p (p^(j+1))).comp ψ = χ ∧ Function.Surjective (u.prod ψ)} =
      if ∀ a : A, a^p = 1 → χ a = 1 then Nat.card (powMonoidHom p : A →* A).ker else 0 := by
  classical
  let e : {ψ : A →* rootsOfUnity (p*p^(j+1)) ℂ //
      (rootPower p (p^(j+1))).comp ψ = χ ∧ Function.Surjective (u.prod ψ)} ≃
      {ψ : A →* rootsOfUnity (p*p^(j+1)) ℂ // (rootPower p (p^(j+1))).comp ψ = χ} :=
    Equiv.subtypeEquivRight (fun ψ => ⟨And.left, fun he => ⟨he,
      (mixed_coordinate_lift_onto_iff p j u ψ).mpr (he.symm ▸ h)⟩⟩)
  rw [Nat.card_congr e]
  by_cases hz : ∀ a : A, a^p = 1 → χ a = 1
  · rw [if_pos hz,card_character_lifts A p (p^(j+1)) χ hz]
  · let : IsEmpty {ψ : A →* rootsOfUnity (p*p^(j+1)) ℂ //
        (rootPower p (p^(j+1))).comp ψ = χ} :=
      ⟨fun ψ => hz ((character_lifts_iff p (p^(j+1)) χ).mp ⟨ψ.val,ψ.property⟩)⟩
    simp [hz]

end Syxtek.CohenLenstra
