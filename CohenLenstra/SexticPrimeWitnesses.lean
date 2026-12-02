import Mathlib

namespace Syxtek.CohenLenstra.SexticPrimeWitnesses

theorem sum_radicals (x w y : ℤ) (h : y^2 = x^2 - 56*x*w + 676*w^2) :
    (x - 26*w + y) * (x + 26*w + y) = 2*x*(x - 28*w + y) := by
  linear_combination h

theorem difference_radicals (x w y : ℤ) (h : y^2 = x^2 - 56*x*w + 676*w^2) :
    (x - 26*w + y) * (x + 26*w - y) = 4*w*(14*x - 338*w + 13*y) := by
  linear_combination -h

theorem four_discriminants (s v : ℤ) :
    let F := s^6 - 56*s^3*v^3 + 676*v^6
    (s^3-26*v^3)^2 - 4*(s*v)^3 = F ∧
    (s^3+26*v^3)^2 - 4*(3*s*v)^3 = F ∧
    (s^3-28*v^3)^2 - 4*(3*v^2)^3 = F ∧
    (28*s^3-676*v^3)^2 - 4*(3*s^2)^3 = 676*F := by
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem marked_kernel_count : ∀ a b : ZMod 3,
    ([a, b, a + b, a - b].count 0) = (if a = 0 ∧ b = 0 then 4 else 1) := by
  decide

theorem witness_partition {α : Type*} [DecidableEq α] (B C N : Finset α)
    (hNC : N ⊆ C) (hCB : C ⊆ B) :
    (B \ C).card + (C \ N).card = B.card - N.card := by
  rw [Finset.card_sdiff_of_subset hCB, Finset.card_sdiff_of_subset hNC]
  have hc := Finset.card_le_card hCB
  have hn := Finset.card_le_card hNC
  omega

end Syxtek.CohenLenstra.SexticPrimeWitnesses
