import CohenLenstra.SurjectionMoments
import Mathlib.Tactic

/-! # Detecting a rank transition by finitely many marked lifts -/

namespace Syxtek.CohenLenstra

open Filter
open scoped BigOperators Topology

/-- The map from elements killed by p to classes modulo p-th powers. -/
def torsionToPowerQuotient (p : ℕ) (A : Type*) [CommGroup A] :
    (powMonoidHom p : A →* A).ker →* A ⧸ (powMonoidHom p : A →* A).range :=
  (QuotientGroup.mk' _).comp (powMonoidHom p : A →* A).ker.subtype

theorem power_quotient_kernel_iff (p : ℕ) {A : Type*} [CommGroup A]
    (x : (powMonoidHom p : A →* A).ker) :
    torsionToPowerQuotient p A x = 1 ↔ ∃ a : A, a^p = (x : A) :=
  QuotientGroup.eq_one_iff (N := (powMonoidHom p : A →* A).range) (x : A)

theorem torsion_card_eq_power_quotient (p : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (powMonoidHom p : A →* A).ker = Nat.card (A ⧸ (powMonoidHom p : A →* A).range) := by
  let f : A →* A := powMonoidHom p
  have ker_count := f.ker.card_eq_card_quotient_mul_card_subgroup
  have image_count := f.range.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, Nat.mul_comm] at ker_count
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (ker_count.symm.trans image_count)

/-- Killing a marked element in the layer of p^n-th powers detects a p^(n+1)-th root in A. -/
theorem power_layer_kernel_iff (p n : ℕ) {A : Type*} [CommGroup A]
    (x : (powMonoidHom p :
      (powMonoidHom (p^n) : A →* A).range →* (powMonoidHom (p^n) : A →* A).range).ker) :
    torsionToPowerQuotient p _ x = 1 ↔ ∃ a : A, a^(p^(n+1)) = x.val.val := by
  rw [power_quotient_kernel_iff]
  constructor
  · rintro ⟨⟨_,a,rfl⟩,h⟩
    exact ⟨a, by simpa [pow_succ, pow_mul] using congrArg Subtype.val h⟩
  · rintro ⟨a,h⟩
    exact ⟨⟨a^(p^n),a,rfl⟩, Subtype.ext (by simpa [pow_succ, pow_mul] using h)⟩

theorem triangular_rank_limits (w : ℕ → ℕ → ℝ)
    (below : ∀ k s, s < k → w k s = 0) (diagonal : ∀ k, w k k ≠ 0)
    (d : ℕ → ℕ → ℝ) (r : ℕ) :
    (∀ k ≤ r, Tendsto (fun X => ∑ s ∈ Finset.range (r+1), w k s * d s X) atTop (𝓝 0)) ↔
      ∀ s ≤ r, Tendsto (d s) atTop (𝓝 0) := by
  constructor
  · induction r with
    | zero =>
      intro moments s hs
      have eq : s = 0 := by omega
      subst s
      simpa [← mul_assoc,diagonal] using ((moments 0 (by omega)).const_mul (w 0 0)⁻¹)
    | succ r ih =>
      intro moments
      have topSum (X : ℕ) :
          (∑ s ∈ Finset.range (r+1+1), w (r+1) s * d s X) = w (r+1) (r+1) * d (r+1) X := by
        rw [Finset.sum_range_succ]
        have z : (∑ s ∈ Finset.range (r+1), w (r+1) s * d s X) = 0 :=
          Finset.sum_eq_zero fun s hs => by rw [below _ _ (Finset.mem_range.mp hs), zero_mul]
        rw [z, zero_add]
      have last : Tendsto (d (r+1)) atTop (𝓝 0) := by
        have orig := moments (r+1) (by omega)
        simp only [topSum] at orig
        simpa [← mul_assoc,diagonal] using orig.const_mul (w (r+1) (r+1))⁻¹
      have rest : ∀ k ≤ r,
          Tendsto (fun X => ∑ s ∈ Finset.range (r+1), w k s * d s X) atTop (𝓝 0) := by
        intro k hk
        have full := moments k (by omega)
        have diff := full.sub (last.const_mul (w k (r+1)))
        simpa only [Finset.sum_range_succ (f := fun s => w k s * d s _) (r+1),
          add_sub_cancel_right, mul_zero, sub_zero] using diff
      intro s hs
      rcases Nat.eq_or_lt_of_le hs with he | hl
      · simpa [he] using last
      · exact ih rest s (by omega)
  · intro terms k _
    simpa using tendsto_finsetSum (Finset.range (r+1)) (fun s hs =>
      (terms s (by have := Finset.mem_range.mp hs; omega)).const_mul (w k s))

theorem marked_rank_lift_limits {p : ℕ} (hp : 1 < p) (d : ℕ → ℕ → ℝ) (r : ℕ) :
    (∀ k ≤ r, Tendsto
        (fun X => ∑ s ∈ Finset.range (r+1), momentFactor p k ((p : ℝ)^s) * d s X) atTop (𝓝 0)) ↔
      ∀ s ≤ r, Tendsto (d s) atTop (𝓝 0) := by
  apply triangular_rank_limits
  · intro k s hs
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hs) (sub_self _)
  · intro k
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    exact (Finset.prod_pos fun i hi =>
      sub_pos.mpr (pow_lt_pow_right₀ hp' (Finset.mem_range.mp hi))).ne'

end Syxtek.CohenLenstra
