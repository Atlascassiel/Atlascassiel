import CohenLenstra.ExactProfileCriterion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # One finite Hom count recognizes a given finite abelian Sylow group -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField

def digitSum (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range n, f i * B^i

private theorem digitSum_lt (B n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) :
    digitSum B n f < B^n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    have smaller := ih (fun i hi => hf i (by omega))
    have next := Nat.mul_le_mul_right (B^n) (show f n + 1 ≤ B from hf n (by omega))
    rw [Nat.add_mul, one_mul, ← pow_succ'] at next
    rw [digitSum, Finset.sum_range_succ]
    change digitSum B n f + f n * B^n < _
    omega

private theorem digitSum_inj (B n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < B) (hg : ∀ i < n, g i < B)
    (same : digitSum B n f = digitSum B n g) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf' (i : ℕ) (hi : i < n) := hf i (by omega)
    have hg' (i : ℕ) (hi : i < n) := hg i (by omega)
    have lf := digitSum_lt B n f hf'
    have lg := digitSum_lt B n g hg'
    have pair : digitSum B n f + f n*B^n = digitSum B n g + g n*B^n := by
      simpa only [digitSum, Finset.sum_range_succ] using same
    have last : f n = g n := by
      rcases lt_trichotomy (f n) (g n) with less | eq | more
      · have h := Nat.mul_le_mul_right (B^n) (show f n+1 ≤ g n from less)
        rw [Nat.add_mul,one_mul] at h
        omega
      · exact eq
      · have h := Nat.mul_le_mul_right (B^n) (show g n+1 ≤ f n from more)
        rw [Nat.add_mul,one_mul] at h
        omega
    rw [last] at pair
    intro i hi
    by_cases lower : i < n
    · exact ih hf' hg' (Nat.add_right_cancel pair) i lower
    · simpa only [show i = n by omega] using last

/-- The unknown input may have arbitrarily large entries. Monotonicity rules
out a hidden carry when its code equals that of a bounded target. -/
theorem recover_monotone_digits (B J : ℕ) (f g : ℕ → ℕ)
    (mono : Monotone f) (hg : ∀ i < J, g i < B) :
    digitSum B J f = digitSum B J g ↔ ∀ i < J, f i = g i := by
  constructor
  · intro same
    cases J with
    | zero => simp
    | succ n =>
      have small := digitSum_lt B (n+1) g hg
      have single : f n * B^n ≤ digitSum B (n+1) f :=
        Finset.single_le_sum (f := fun i => f i * B^i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have last : f n < B := by
        by_contra! too
        have h := Nat.mul_le_mul_right (B^n) too
        rw [← pow_succ'] at h
        omega
      exact digitSum_inj B (n+1) f g
        (fun i hi => (mono (by omega : i ≤ n)).trans_lt last) hg same
  · intro eq
    exact Finset.sum_congr rfl (fun i hi => by rw [eq i (Finset.mem_range.mp hi)])

private abbrev ProbeIndex (B J : ℕ) := Σ i : Fin J, Fin (B^(i:ℕ))

/-- Level i+1 has B^i cyclic factors of order p^(i+1). -/
abbrev HomProbe (p B J : ℕ) := CyclicFactors p (fun i : ProbeIndex B J => (i.1:ℕ)+1)

private noncomputable def probeDigit (p : ℕ) (A : Type*) [CommGroup A] (i : ℕ) :=
  Nat.log p (torsionProfile p A (i+1))

private theorem pow_log_profile (p j : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] [Finite A] :
    p^(Nat.log p (torsionProfile p A j)) = torsionProfile p A j := by
  let K := (powMonoidHom (p^j) : A →* A).ker
  have hK : IsPGroup p K := by
    intro x
    exact ⟨j,Subtype.ext (show x.val^(p^j) = 1 from x.property)⟩
  obtain ⟨k,h⟩ := hK.exists_card_eq
  change p^(Nat.log p (Nat.card K)) = Nat.card K
  rw [h,Nat.log_pow (Fact.out : p.Prime).one_lt]

private theorem probeDigit_mono (p : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Monotone (probeDigit p A) := by
  intro i j hij
  apply Nat.log_mono_right
  apply Subgroup.card_le_of_le
  intro x hx
  obtain ⟨m,hm⟩ := pow_dvd_pow p (show i+1 ≤ j+1 by omega)
  change x^(p^(j+1)) = 1
  rw [hm,pow_mul,show x^(p^(i+1)) = 1 from hx,one_pow]

private theorem homProbe_card (p B J : ℕ) [Fact p.Prime]
    (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* HomProbe p B J) = p^(digitSum B J (probeDigit p A)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [card_homs_cyclic_factors]
  change (∏ i : ProbeIndex B J, torsionProfile p A ((i.1:ℕ)+1)) = _
  have factors : (∏ i : ProbeIndex B J, torsionProfile p A ((i.1:ℕ)+1)) =
      ∏ i : ProbeIndex B J, p^(probeDigit p A i.1) :=
    Finset.prod_congr rfl (fun i _ => (pow_log_profile p ((i.1:ℕ)+1) A).symm)
  rw [factors]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa only [digitSum, Nat.cast_id, Nat.mul_comm] using
    (Fin.sum_univ_eq_sum_range (fun i => probeDigit p A i * B^i) J)

/-- For every target G with order at most p^t and exponent dividing p^e, one
explicit Hom count tests the full Sylow group of any finite abelian group A. -/
theorem single_hom_iff_sylow (p B e t : ℕ) [Fact p.Prime] (ht : t < B)
    (A G : Type*) [CommGroup A] [Finite A] [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (hcard : Nat.card G ≤ p^t) (kill : ∀ x : G, x^(p^e) = 1) :
    Nat.card (A →* HomProbe p B (e+1)) = Nat.card (G →* HomProbe p B (e+1)) ↔
      ∃ P : Sylow p A, Nonempty (P ≃* G) := by
  have gdigit (i : ℕ) (_ : i < e+1) : probeDigit p G i < B := by
    have hsub : torsionProfile p G (i+1) ≤ Nat.card G := Subgroup.card_le_card_group _
    have h := Nat.log_mono_right (b := p) (hsub.trans hcard)
    rw [Nat.log_pow (Fact.out : p.Prime).one_lt] at h
    exact h.trans_lt ht
  rw [homProbe_card,homProbe_card,
    (pow_right_injective₀ (Fact.out : p.Prime).pos (Fact.out : p.Prime).ne_one).eq_iff,
    recover_monotone_digits _ _ _ _ (probeDigit_mono p A) gdigit]
  constructor
  · intro eq
    let P : Sylow p A := default
    refine ⟨P,(p_group_iso_iff_bounded_profile p e P G P.isPGroup' hg kill).mpr ?_⟩
    intro j hj
    rw [← torsion_profile_sylow p A P j]
    cases j with
    | zero => simp [torsionProfile]
    | succ j =>
      have same := congrArg (fun v : ℕ => p^v) (eq j (by omega))
      simpa only [probeDigit,pow_log_profile] using same
  · rintro ⟨P,⟨equiv⟩⟩ i _
    exact congrArg (Nat.log p) ((torsion_profile_sylow p A P (i+1)).trans
      (torsion_profile_congr equiv p (i+1)))

def HasQuadHomCount (p B J N : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (A →* HomProbe p B J) = N

noncomputable def singleHomFrequency (p : ℕ) (G : Type*) [CommGroup G] (X : ℕ) : ℝ :=
  let t := Nat.log p (Nat.card G)
  let N := Nat.card (G →* HomProbe p (t+1) (t+1))
  (((imagQuadRadicandsUpTo X).filter (HasQuadHomCount p (t+1) (t+1) N)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card

/-- The single Hom count and the original event give identical numerators at
every discriminant cutoff, including cutoffs with an empty sample. -/
theorem quadratic_single_hom_frequency_eq (p : ℕ) [Fact p.Prime] (G : Type*)
    [CommGroup G] [Finite G] (hg : IsPGroup p G) (X : ℕ) :
    singleHomFrequency p G X =
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        (imagQuadRadicandsUpTo X).card := by
  let t := Nat.log p (Nat.card G)
  have order : Nat.card G = p^t := by
    obtain ⟨n,hn⟩ := hg.exists_card_eq
    simp [t,hn,Nat.log_pow (Fact.out : p.Prime).one_lt]
  have kill (x : G) : x^(p^t) = 1 := by rw [← order]; exact pow_card_eq_one'
  have pred : HasQuadHomCount p (t+1) (t+1) (Nat.card (G →* HomProbe p (t+1) (t+1))) =
      HasQuadPSylowIso p G := by
    funext d
    apply propext
    unfold HasQuadHomCount HasQuadPSylowIso
    apply exists_congr
    intro hs
    apply exists_congr
    intro hn
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    exact single_hom_iff_sylow p (t+1) t t (by omega)
      (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) G hg order.le kill
  change (((imagQuadRadicandsUpTo X).filter _).card : ℝ) / _ = _
  rw [pred]

universe u

theorem exact_quadratic_iff_single_hom :
    (type_of% @CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.{u}) ↔
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type u) [CommGroup G] [Fintype G], IsPGroup p G →
      Tendsto (singleHomFrequency p G) atTop (nhds (cohenLenstraWeight p 0 G)) := by
  constructor <;> intro h p _ hp G _ _ hg
  · simpa only [funext (quadratic_single_hom_frequency_eq p G hg)] using h p hp G hg
  · simpa only [funext (quadratic_single_hom_frequency_eq p G hg)] using h p hp G hg

end Syxtek.CohenLenstra
