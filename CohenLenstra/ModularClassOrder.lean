import CohenLenstra.OrderCharacters
import CohenLenstra.SmallPrimeCriterion

/-! # Recovering the exact order hypothesis from a sequence of coefficient tests -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics Filter
open scoped Classical NumberField

def firstClassCoefficient {ι : Type*} (factor raw : ι → ℚ) : List ι → ℚ
  | [] => 0
  | q :: tail => if factor q = 0 then firstClassCoefficient factor raw tail else raw q / factor q

theorem first_class_coefficient_exact {ι : Type*} (qs : List ι) (factor raw : ι → ℚ) (h : ℚ)
    (values : ∀ q ∈ qs, raw q = h * factor q) :
    firstClassCoefficient factor raw qs = if ∃ q ∈ qs, factor q ≠ 0 then h else 0 := by
  classical
  induction qs with
  | nil => simp [firstClassCoefficient]
  | cons q qs ih =>
    by_cases hz : factor q = 0
    · have tail := ih (fun r hr => values r (List.mem_cons_of_mem _ hr))
      have witnesses : (∃ r ∈ q :: qs, factor r ≠ 0) ↔ ∃ r ∈ qs, factor r ≠ 0 := by
        constructor
        · rintro ⟨r, hr, ne⟩
          rcases List.mem_cons.mp hr with eq | mem
          · exact False.elim (ne (eq ▸ hz))
          · exact ⟨r, mem, ne⟩
        · rintro ⟨r, hr, ne⟩
          exact ⟨r, List.mem_cons_of_mem _ hr, ne⟩
      simpa [firstClassCoefficient, hz, witnesses] using tail
    · simp [firstClassCoefficient, hz, values q List.mem_cons_self]

theorem valuation_layer_modEq {p r a h : ℕ} (hp : p.Prime) (hn : h ≠ 0)
    (eqv : a ≡ h [MOD p^(r+1)]) :
    (p^r ∣ a ∧ ¬p^(r+1) ∣ a) ↔ h.factorization p = r := by
  rw [eqv.dvd_iff (pow_dvd_pow p (Nat.le_succ r)), eqv.dvd_iff (dvd_refl _),
    hp.pow_dvd_iff_le_factorization hn, hp.pow_dvd_iff_le_factorization hn]
  omega

private def classOrderLayer (p r : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r

private theorem orderShare_layer (p X r : ℕ) :
    orderShare p X r = quadraticFieldShare X (classOrderLayer p r) := by
  unfold orderShare quadraticFieldShare
  apply congrArg (fun s : Finset ℤ => (s.card : ℝ) / (imagQuadRadicandsUpTo X).card)
  ext d
  simp only [Finset.mem_filter, classOrderLayer]

private theorem shareError (X : ℕ) (f g bad : ℤ → Prop)
    (agrees : ∀ d ∈ imagQuadRadicandsUpTo X, ¬bad d → (f d ↔ g d)) :
    |quadraticFieldShare X f - quadraticFieldShare X g| ≤ quadraticFieldShare X bad := by
  have den : (0 : ℝ) ≤ (imagQuadRadicandsUpTo X).card := Nat.cast_nonneg _
  unfold quadraticFieldShare
  rw [← sub_div, abs_div, abs_of_nonneg den]
  exact div_le_div_of_nonneg_right (card_filter_transfer (imagQuadRadicandsUpTo X) f g bad agrees) den

theorem r1_order_iff_coefficient_tests (a : ℕ → ℕ → ℕ → ℤ → ℕ) (bad : ℕ → ℕ → ℕ → ℤ → Prop)
    (valid : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r X d,
      d ∈ imagQuadRadicandsUpTo X → ¬ bad p r X d →
      ∀ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      a p r X d ≡ Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) [MOD p^(r+1)])
    (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r,
      Tendsto (fun X => quadraticFieldShare X (bad p r X)) atTop (nhds 0)) :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.H1 ↔
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r,
      Tendsto (fun X => quadraticFieldShare X (fun d => p^r ∣ a p r X d ∧ ¬p^(r+1) ∣ a p r X d))
        atTop (nhds (predictedOrderShare p r)) := by
  let share (p r X : ℕ) := quadraticFieldShare X (fun d => p^r ∣ a p r X d ∧ ¬p^(r+1) ∣ a p r X d)
  have gap (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r X : ℕ) :
      |orderShare p X r - share p r X| ≤ quadraticFieldShare X (bad p r X) := by
    rw [orderShare_layer]
    dsimp only [share]
    refine shareError X (classOrderLayer p r)
      (fun d => p^r ∣ a p r X d ∧ ¬p^(r+1) ∣ a p r X d) (bad p r X) ?_
    intro d hd good
    obtain ⟨inside, sf, _⟩ := Finset.mem_filter.mp hd
    have ne : d ≠ 1 := by
      have below := (Finset.mem_Icc.mp inside).2
      omega
    let _ : Fact (Squarefree d) := ⟨sf⟩
    let _ : Fact (d ≠ 1) := ⟨ne⟩
    have layer := valuation_layer_modEq (Fact.out : p.Prime)
      (h := Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))) Nat.card_pos.ne'
      (valid p hp r X d hd good sf ne)
    constructor
    · rintro ⟨_, _, hv⟩
      exact layer.mpr hv
    · intro hv
      exact ⟨sf, ne, layer.mp hv⟩
  have diff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℕ) :
      Tendsto (fun X => orderShare p X r - share p r X) atTop (nhds 0) := by
    have den := density p hp r
    have lower : Tendsto (fun X => -quadraticFieldShare X (bad p r X)) atTop (nhds 0) := by
      simpa only [neg_zero] using den.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower den
      (fun X => (abs_le.mp (gap p hp r X)).1) (fun X => (abs_le.mp (gap p hp r X)).2)
  constructor <;> intro rates p _ hp r
  · have source : Tendsto (fun X => orderShare p X r) atTop (nhds (predictedOrderShare p r)) :=
      rates p hp r
    simpa only [sub_sub_cancel, sub_zero, share] using source.sub (diff p hp r)
  · change Tendsto (fun X => orderShare p X r) atTop (nhds (predictedOrderShare p r))
    have source := rates p hp r
    simpa only [share, sub_add_cancel, zero_add] using (diff p hp r).add source

end Syxtek.CohenLenstra
