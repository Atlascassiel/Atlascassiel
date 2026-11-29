import FormalConjectures.OptimizationConstants.«14»
import Mathlib.Tactic

-- Reused from reductions/Constant14.c14_ge_4.R1.lean at 1dbce226fbc8adc1c5c30347b7adb92746bacdfc.

namespace OMA.R_Constant14_c14_ge_4_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-!
Reduction of `4 ≤ C14` to four statements. What `main` itself proves: soundness of the copied
one-sided LK calculus for Tarski semantics, and that `ZFSet` satisfies every axiom of the formalized
ZFC (both schemas included). So a sentence false in `ZFSet` is unprovable, which turns the
proof-theoretic half of the nonemptiness of the defining set into the purely semantic `H3`.
No helper definition is used: the truth predicate is obtained from an existence lemma (`exEv`).

* `H1`: a halting machine with at most 3 states is provably halting (Sigma-1 completeness).
* `H2`: a non-halting machine with at most 3 states is provably non-halting (Lin and Rado, inside ZFC).
* `H3`: in the standard model `ZFSet`, `halts M` is false for every non-halting machine. The truth
  predicate is given by its Tarski clauses, so the statement mentions no proof system.
* `H4`: some non-halting machine has a non-halting statement that ZFC cannot prove (Goedel).
-/

/-- Sigma-1 completeness for machines with at most 3 states. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 4 → M.IsHalting →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)

/-- ZFC refutes halting for every non-halting machine with at most 3 states. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 4 → ¬ M.IsHalting →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- Faithfulness in the standard model: for any truth predicate `tr` on `ZFSet` obeying Tarski's
clauses, `halts M` is false whenever `M` does not halt. -/
def H3 : Prop :=
  ∀ tr : ∀ {m : ℕ}, (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop,
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}), tr e Semiformula.verum) →
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}), ¬ tr e Semiformula.falsum) →
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      (tr e (Semiformula.rel Language.Set.Rel.eq ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i = e j)) →
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      (tr e (Semiformula.rel Language.Set.Rel.mem ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i ∈ e j)) →
    (∀ {m k : ℕ} (e : Fin m → ZFSet.{0}) (r : Language.Set.Rel k) (v : Fin k → Semiterm ℒₛₑₜ Empty m),
      (tr e (Semiformula.nrel r v) ↔ ¬ tr e (Semiformula.rel r v))) →
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m),
      (tr e (Semiformula.and φ ψ) ↔ tr e φ ∧ tr e ψ)) →
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m),
      (tr e (Semiformula.or φ ψ) ↔ tr e φ ∨ tr e ψ)) →
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)),
      (tr e (Semiformula.all φ) ↔ ∀ d, tr (Matrix.vecCons d e) φ)) →
    (∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)),
      (tr e (Semiformula.exs φ) ↔ ∃ d, tr (Matrix.vecCons d e) φ)) →
    ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)), ¬ M.IsHalting →
      ¬ tr (Fin.elim0 : Fin 0 → ZFSet.{0}) (Constant14.halts M)

/-- Incompleteness: a non-halting machine whose non-halting is not provable in ZFC. -/
def H4 : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)),
    ¬ M.IsHalting ∧ ¬ FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- Term evaluation in `ZFSet` (there are no function symbols). -/
lemma exTv : ∃ tv : ∀ {ξ : Type} {n : ℕ}, (Fin n → ZFSet.{0}) → (ξ → ZFSet.{0}) →
      Semiterm ℒₛₑₜ ξ n → ZFSet.{0},
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {ξ} {n} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- A Tarski truth predicate for the structure `ZFSet`, for formulas with free variables in any
type `ξ : Type`. Obtained by recursion on formulas; used below through `exEv.choose`. -/
lemma exEv : ∃ ev : ∀ {ξ : Type} {n : ℕ}, (Fin n → ZFSet.{0}) → (ξ → ZFSet.{0}) →
      Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}),
      (ev e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}),
      (ev e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1))) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1))) ∧
    (∀ {ξ : Type} {n k : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (r : (ℒₛₑₜ).Rel k)
      (v : Fin k → Semiterm ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.nrel r v) ↔ ¬ ev e ε (Semiformula.rel r v))) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.and φ ψ) ↔ ev e ε φ ∧ ev e ε ψ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      (ev e ε (Semiformula.or φ ψ) ↔ ev e ε φ ∨ ev e ε ψ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      (ev e ε (Semiformula.all φ) ↔ ∀ d, ev (Matrix.vecCons d e) ε φ)) ∧
    (∀ {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      (ev e ε (Semiformula.exs φ) ↔ ∃ d, ev (Matrix.vecCons d e) ε φ)) :=
  ⟨fun {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → ZFSet.{0}) → Prop)
        (fun {m} _ => True)
        (fun {m} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => exTv.choose e' ε (w 0) ∈ exTv.choose e' ε (w 1)) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => exTv.choose e' ε (w 0) ∈ exTv.choose e' ε (w 1)) k r v)
        (fun {m} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {m} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {m} _ ih e' => ∀ d, ih (Matrix.vecCons d e'))
        (fun {m} _ ih e' => ∃ d, ih (Matrix.vecCons d e'))
        n φ e,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

lemma tv_bvar {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i : Semiterm ℒₛₑₜ ξ n) = e i := exTv.choose_spec.1 e ε i

lemma tv_fvar {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x : Semiterm ℒₛₑₜ ξ n) = ε x := exTv.choose_spec.2 e ε x

lemma ev_verum_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) :
    exEv.choose e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True := exEv.choose_spec.1 e ε

lemma ev_falsum_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0}) :
    exEv.choose e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEv.choose_spec.2.1 e ε

lemma ev_rel_eq_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := exEv.choose_spec.2.2.1 e ε v

lemma ev_rel_mem_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1) := exEv.choose_spec.2.2.2.1 e ε v

lemma ev_nrel_c {ξ : Type} {n k : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.nrel r v) ↔ ¬ exEv.choose e ε (Semiformula.rel r v) :=
  exEv.choose_spec.2.2.2.2.1 e ε r v

lemma ev_and_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.and φ ψ) ↔ exEv.choose e ε φ ∧ exEv.choose e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.1 e ε φ ψ

lemma ev_or_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.or φ ψ) ↔ exEv.choose e ε φ ∨ exEv.choose e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 e ε φ ψ

lemma ev_all_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.all φ) ↔ ∀ d, exEv.choose (Matrix.vecCons d e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 e ε φ

lemma ev_exs_c {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.exs φ) ↔ ∃ d, exEv.choose (Matrix.vecCons d e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2 e ε φ

lemma ev_congr {ξ : Type} {n : ℕ} {e e' : Fin n → ZFSet.{0}} {ε ε' : ξ → ZFSet.{0}}
    (φ : Semiformula ℒₛₑₜ ξ n) (h1 : e = e') (h2 : ε = ε') :
    exEv.choose e ε φ ↔ exEv.choose e' ε' φ := by
  subst h1 h2
  exact Iff.rfl

lemma ev_neg {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.neg φ) ↔ ¬ exEv.choose e ε φ := by
  induction φ with
  | verum => simp [Semiformula.neg, ev_verum_c, ev_falsum_c]
  | falsum => simp [Semiformula.neg, ev_verum_c, ev_falsum_c]
  | rel r v => simp [Semiformula.neg, ev_nrel_c]
  | nrel r v => simp [Semiformula.neg, ev_nrel_c]
  | and φ ψ ih1 ih2 => simp only [Semiformula.neg, ev_and_c, ev_or_c, ih1, ih2]; tauto
  | or φ ψ ih1 ih2 => simp only [Semiformula.neg, ev_and_c, ev_or_c, ih1, ih2]; tauto
  | all φ ih => simp only [Semiformula.neg, ev_all_c, ev_exs_c, ih]; exact not_forall.symm
  | exs φ ih => simp only [Semiformula.neg, ev_all_c, ev_exs_c, ih]; exact not_exists.symm

lemma tval_rew {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
    (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) = exTv.choose (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) t := by
  cases t with
  | bvar i =>
    exact (tv_bvar (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) i).symm
  | fvar x =>
    exact (tv_fvar (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) x).symm
  | func f v => exact (f : Empty).elim

lemma tval_bShift {ξ : Type} {n : ℕ} (d : ZFSet.{0}) (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (Matrix.vecCons d e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i =>
    exact (tv_bvar (Matrix.vecCons d e) ε (Fin.succ i)).trans
      ((Matrix.cons_val_succ d e i).trans (tv_bvar e ε i).symm)
  | fvar x => exact (tv_fvar (Matrix.vecCons d e) ε x).trans (tv_fvar e ε x).symm
  | func f v => exact (f : Empty).elim

lemma tval_q {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
    (d : ZFSet.{0}) (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}) :
    (fun i => exTv.choose (Matrix.vecCons d e) ε (ω.q (Semiterm.bvar i))) =
      Matrix.vecCons d (fun i => exTv.choose e ε (ω (Semiterm.bvar i))) ∧
    (fun x => exTv.choose (Matrix.vecCons d e) ε (ω.q (Semiterm.fvar x))) =
      (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) := by
  constructor
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (tv_bvar (Matrix.vecCons d e) ε 0).trans (Matrix.cons_val_zero d e)
    · exact tval_bShift d e ε (ω (Semiterm.bvar j))
  · funext x
    exact tval_bShift d e ε (ω (Semiterm.fvar x))

lemma ev_rel_congr {ξ₁ ξ₂ : Type} {n₁ n₂ k : ℕ} (r : (ℒₛₑₜ).Rel k)
    (e₁ : Fin n₁ → ZFSet.{0}) (ε₁ : ξ₁ → ZFSet.{0}) (e₂ : Fin n₂ → ZFSet.{0}) (ε₂ : ξ₂ → ZFSet.{0})
    (v₁ : Fin k → Semiterm ℒₛₑₜ ξ₁ n₁) (v₂ : Fin k → Semiterm ℒₛₑₜ ξ₂ n₂)
    (h : ∀ i, exTv.choose e₁ ε₁ (v₁ i) = exTv.choose e₂ ε₂ (v₂ i)) :
    exEv.choose e₁ ε₁ (Semiformula.rel r v₁) ↔ exEv.choose e₂ ε₂ (Semiformula.rel r v₂) := by
  cases r with
  | eq => rw [ev_rel_eq_c, ev_rel_eq_c, h 0, h 1]
  | mem => rw [ev_rel_mem_c, ev_rel_mem_c, h 0, h 1]

lemma ev_rew {ξ₁ ξ₂ : Type} {n₁ : ℕ} (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    ∀ {n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (e : Fin n₂ → ZFSet.{0}) (ε : ξ₂ → ZFSet.{0}),
    exEv.choose e ε (Semiformula.rewAux ω φ) ↔
      exEv.choose (fun i => exTv.choose e ε (ω (Semiterm.bvar i)))
        (fun x => exTv.choose e ε (ω (Semiterm.fvar x))) φ := by
  induction φ with
  | verum =>
    intro n₂ ω e ε
    show exEv.choose e ε Semiformula.verum ↔ _
    rw [ev_verum_c, ev_verum_c]
  | falsum =>
    intro n₂ ω e ε
    show exEv.choose e ε Semiformula.falsum ↔ _
    rw [ev_falsum_c, ev_falsum_c]
  | rel r v =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.rel r (fun i => ω (v i))) ↔ _
    exact ev_rel_congr r _ _ _ _ _ _ (fun i => tval_rew ω e ε (v i))
  | nrel r v =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.nrel r (fun i => ω (v i))) ↔ _
    rw [ev_nrel_c, ev_nrel_c]
    exact not_congr (ev_rel_congr r _ _ _ _ _ _ (fun i => tval_rew ω e ε (v i)))
  | and φ ψ ih1 ih2 =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.and (Semiformula.rewAux ω φ) (Semiformula.rewAux ω ψ)) ↔ _
    rw [ev_and_c, ev_and_c]
    exact and_congr (ih1 ω e ε) (ih2 ω e ε)
  | or φ ψ ih1 ih2 =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.or (Semiformula.rewAux ω φ) (Semiformula.rewAux ω ψ)) ↔ _
    rw [ev_or_c, ev_or_c]
    exact or_congr (ih1 ω e ε) (ih2 ω e ε)
  | all φ ih =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.all (Semiformula.rewAux ω.q φ)) ↔ _
    rw [ev_all_c, ev_all_c]
    refine forall_congr' fun d => ?_
    exact (ih ω.q (Matrix.vecCons d e) ε).trans (ev_congr φ (tval_q ω d e ε).1 (tval_q ω d e ε).2)
  | exs φ ih =>
    intro n₂ ω e ε
    show exEv.choose e ε (Semiformula.exs (Semiformula.rewAux ω.q φ)) ↔ _
    rw [ev_exs_c, ev_exs_c]
    refine exists_congr fun d => ?_
    exact (ih ω.q (Matrix.vecCons d e) ε).trans (ev_congr φ (tval_q ω d e ε).1 (tval_q ω d e ε).2)

lemma mem_atom {α : Type*} {a x : α} : x ∈ Multiset.atom a ↔ x = a := Multiset.mem_singleton

lemma ev_e0 {ξ : Type} (e e' : Fin 0 → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ 0) :
    exEv.choose e ε φ ↔ exEv.choose e' ε φ := by
  rw [Subsingleton.elim e e']

lemma ev_shift {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0})
    (φ : Semiproposition ℒₛₑₜ n) :
    exEv.choose e ε (Rewriting.shift φ) ↔ exEv.choose e (fun k => ε (k + 1)) φ := by
  show exEv.choose e ε (Semiformula.rewAux Rew.shift φ) ↔ _
  exact (ev_rew φ Rew.shift e ε).trans
    (ev_congr φ (funext fun i => tv_bvar e ε i) (funext fun x => tv_fvar e ε (x + 1)))

lemma ev_free (e : Fin 0 → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (φ : Semiproposition ℒₛₑₜ (0 + 1)) :
    exEv.choose e ε (Rewriting.free φ) ↔
      exEv.choose (Matrix.vecCons (ε 0) e) (fun k => ε (k + 1)) φ := by
  show exEv.choose e ε (Semiformula.rewAux Rew.free φ) ↔ _
  refine (ev_rew φ Rew.free e ε).trans (ev_congr φ ?_ (funext fun x => tv_fvar e ε (x + 1)))
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  exact tv_fvar e ε 0

lemma ev_subst_gen {ξ : Type} {n m : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (φ : Semiformula ℒₛₑₜ ξ m) (v : Fin m → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⇜ v) ↔ exEv.choose (fun i => exTv.choose e ε (v i)) ε φ := by
  show exEv.choose e ε (Semiformula.rewAux (Rew.subst v) φ) ↔ _
  exact (ev_rew φ (Rew.subst v) e ε).trans (ev_congr φ rfl (funext fun x => tv_fvar e ε x))

lemma ev_subst1 (e : Fin 0 → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (φ : Semiproposition ℒₛₑₜ (0 + 1))
    (t : Semiterm ℒₛₑₜ ℕ 0) :
    exEv.choose e ε (φ ⇜ ![t]) ↔ exEv.choose (Matrix.vecCons (exTv.choose e ε t) e) ε φ := by
  refine (ev_subst_gen e ε φ ![t]).trans (ev_congr φ ?_ rfl)
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  rfl

/-- Soundness of the one-sided LK calculus for `ZFSet`. -/
theorem sound {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    ∀ ε : ℕ → ZFSet.{0}, ∃ φ ∈ Γ, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε φ := by
  induction d with
  | identity r v =>
    intro ε
    by_cases h : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε (Semiformula.rel r v)
    · exact ⟨_, Multiset.mem_add.2 (Or.inl (mem_atom.2 rfl)), h⟩
    · exact ⟨Semiformula.nrel r v, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)),
        (ev_nrel_c _ _ r v).2 h⟩
  | cut d1 d2 ih1 ih2 =>
    rename_i Γ φ Δ
    intro ε
    obtain ⟨χ1, h1, e1⟩ := ih1 ε
    obtain ⟨χ2, h2, e2⟩ := ih2 ε
    rcases Multiset.mem_add.1 h1 with h1 | h1
    · exact ⟨χ1, Multiset.mem_add.2 (Or.inl h1), e1⟩
    rcases Multiset.mem_add.1 h2 with h2 | h2
    · exact ⟨χ2, Multiset.mem_add.2 (Or.inr h2), e2⟩
    rw [mem_atom] at h1 h2
    subst h1 h2
    exact absurd e1 ((ev_neg _ _ _).1 e2)
  | contraction d hsub ih =>
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    exact ⟨χ, hsub h, e⟩
  | verum =>
    intro ε
    exact ⟨_, mem_atom.2 rfl, (ev_verum_c _ _).2 trivial⟩
  | or d ih =>
    rename_i Γ φ ψ
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    · refine ⟨φ ⋎ ψ, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)), ?_⟩
      rcases Multiset.mem_add.1 h with h | h
      · rw [mem_atom] at h; subst h; exact (ev_or_c _ _ _ _).2 (Or.inl e)
      · rw [mem_atom] at h; subst h; exact (ev_or_c _ _ _ _).2 (Or.inr e)
  | and d1 d2 ih1 ih2 =>
    rename_i Γ φ ψ
    intro ε
    obtain ⟨χ1, h1, e1⟩ := ih1 ε
    obtain ⟨χ2, h2, e2⟩ := ih2 ε
    rcases Multiset.mem_add.1 h1 with h1 | h1
    · exact ⟨χ1, Multiset.mem_add.2 (Or.inl h1), e1⟩
    rcases Multiset.mem_add.1 h2 with h2 | h2
    · exact ⟨χ2, Multiset.mem_add.2 (Or.inl h2), e2⟩
    rw [mem_atom] at h1 h2
    subst h1 h2
    exact ⟨_, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)), (ev_and_c _ _ _ _).2 ⟨e1, e2⟩⟩
  | all d ih =>
    rename_i Γ φ
    intro ε
    by_cases hΓ : ∃ χ ∈ Γ, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε χ
    · obtain ⟨χ, h, e⟩ := hΓ
      exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    refine ⟨∀¹ φ, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)), ?_⟩
    refine (ev_all_c _ _ _).2 ?_
    intro x
    let ε' : ℕ → ZFSet.{0} := fun k => Nat.casesOn k x ε
    obtain ⟨χ, h, e⟩ := ih ε'
    rcases Multiset.mem_add.1 h with h | h
    · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.1 h
      exact absurd ⟨ψ, hψ, (ev_shift _ ε' ψ).1 e⟩ hΓ
    · rw [mem_atom] at h
      subst h
      exact (ev_free _ ε' φ).1 e
  | exs d ih =>
    rename_i Γ φ t
    intro ε
    obtain ⟨χ, h, e⟩ := ih ε
    rcases Multiset.mem_add.1 h with h | h
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl h), e⟩
    · rw [mem_atom] at h
      subst h
      exact ⟨∃¹ φ, Multiset.mem_add.2 (Or.inr (mem_atom.2 rfl)),
        (ev_exs_c _ _ _).2 ⟨exTv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε t,
          (ev_subst1 _ ε φ t).1 e⟩⟩

lemma ev_emb {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (σ : Semisentence ℒₛₑₜ n) :
    exEv.choose e ε (Rewriting.emb σ : Semiproposition ℒₛₑₜ n) ↔
      exEv.choose e (Empty.elim : Empty → ZFSet.{0}) σ := by
  show exEv.choose e ε (Semiformula.rewAux Rew.emb σ) ↔ _
  exact (ev_rew σ Rew.emb e ε).trans
    (ev_congr σ (funext fun i => tv_bvar e ε i) (funext fun x => x.elim))

theorem sound_theory {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hT : ∀ ψ ∈ T, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) ψ)
    (h : FFL.Entailment.Provable T σ) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) σ := by
  obtain ⟨pf⟩ := h
  have hv := sound pf.derivation (fun _ => (∅ : ZFSet.{0}))
  obtain ⟨χ, hχ, he⟩ := hv
  obtain ⟨χ0, h0, rfl⟩ := Multiset.mem_map.1 hχ
  rw [ev_emb] at he
  rcases Multiset.mem_add.1 h0 with h0 | h0
  · rw [mem_atom] at h0
    subst h0
    exact (ev_e0 _ _ _ _).1 he
  · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.1 h0
    have := (ev_neg _ _ ψ).1 he
    exact absurd ((ev_e0 _ _ _ _).1 (hT ψ (pf.axioms_mem ψ hψ))) this

lemma ev_eq {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  show exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq
    (fun i => (Rew.subst ![t, u]) ((Rew.emb : Rew ℒₛₑₜ Empty 2 ξ 2) (Semiterm.bvar i)))) ↔ _
  rw [ev_rel_eq_c]
  exact Iff.rfl

lemma ev_mem {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})
    (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      exTv.choose e ε t ∈ exTv.choose e ε u := by
  show exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem
    (fun i => (Rew.subst ![t, u]) ((Rew.emb : Rew ℒₛₑₜ Empty 2 ξ 2) (Semiterm.bvar i)))) ↔ _
  rw [ev_rel_mem_c]
  exact Iff.rfl

section simpset
variable {ξ : Type} {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ξ → ZFSet.{0})

@[simp] lemma tval_bvar (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i : Semiterm ℒₛₑₜ ξ n) = e i := tv_bvar e ε i
@[simp] lemma tval_fvar (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x : Semiterm ℒₛₑₜ ξ n) = ε x := tv_fvar e ε x
@[simp] lemma ev_and' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⋏ ψ) ↔ exEv.choose e ε φ ∧ exEv.choose e ε ψ := ev_and_c e ε φ ψ
@[simp] lemma ev_or' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⋎ ψ) ↔ exEv.choose e ε φ ∨ exEv.choose e ε ψ := ev_or_c e ε φ ψ
@[simp] lemma ev_not' (φ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (∼φ) ↔ ¬ exEv.choose e ε φ := ev_neg e ε φ
@[simp] lemma ev_imp' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ 🡒 ψ) ↔ (exEv.choose e ε φ → exEv.choose e ε ψ) := by
  show exEv.choose e ε (Semiformula.or (Semiformula.neg φ) ψ) ↔ _
  rw [ev_or_c, ev_neg]; tauto
@[simp] lemma ev_iff' (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ 🡘 ψ) ↔ (exEv.choose e ε φ ↔ exEv.choose e ε ψ) := by
  show exEv.choose e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and', ev_imp', ev_imp']; tauto
@[simp] lemma ev_all' (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (∀¹ φ) ↔ ∀ d, exEv.choose (Matrix.vecCons d e) ε φ := ev_all_c e ε φ
@[simp] lemma ev_exs' (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (∃¹ φ) ↔ ∃ d, exEv.choose (Matrix.vecCons d e) ε φ := ev_exs_c e ε φ
@[simp] lemma ev_top' : exEv.choose e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := ev_verum_c e ε
@[simp] lemma ev_subst' {m : ℕ} (φ : Semiformula ℒₛₑₜ ξ m) (v : Fin m → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (φ ⇜ v) ↔ exEv.choose (fun i => exTv.choose e ε (v i)) ε φ :=
  ev_subst_gen e ε φ v
@[simp] lemma ev_eq' (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u :=
  ev_eq e ε t u
@[simp] lemma ev_mem' (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      exTv.choose e ε t ∈ exTv.choose e ε u :=
  ev_mem e ε t u
@[simp] lemma ev_ballMem (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.ballMem t φ) ↔
      ∀ d ∈ exTv.choose e ε t, exEv.choose (Matrix.vecCons d e) ε φ := by
  show exEv.choose e ε (∀¹ _) ↔ _
  rw [ev_all']
  refine forall_congr' fun d => ?_
  rw [ev_imp', ev_mem']
  simp [tval_bShift]
@[simp] lemma ev_bexsMem (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose e ε (Semiformula.bexsMem t φ) ↔
      ∃ d ∈ exTv.choose e ε t, exEv.choose (Matrix.vecCons d e) ε φ := by
  show exEv.choose e ε (∃¹ _) ↔ _
  rw [ev_exs']
  refine exists_congr fun d => ?_
  show exEv.choose _ ε (Semiformula.and _ _) ↔ _
  rw [ev_and_c, ev_mem']
  simp [tval_bShift]
@[simp] lemma ev_rel_eq (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) := ev_rel_eq_c e ε v
@[simp] lemma ev_rel_mem (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      exTv.choose e ε (v 0) ∈ exTv.choose e ε (v 1) := ev_rel_mem_c e ε v
end simpset

lemma sat_empty : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.empty := by
  unfold Axiom.empty
  simp
  exact ⟨∅, fun y => ZFSet.notMem_empty y⟩

lemma sat_ext : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.extentionality := by
  unfold Axiom.extentionality
  simp
  intro x y
  exact ⟨fun h => by simp [h], fun h => ZFSet.ext fun z => h z⟩

lemma sat_pairing : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.pairing := by
  unfold Axiom.pairing
  simp
  intro x y
  exact ⟨{y, x}, fun w => by simp [or_comm]⟩

lemma sat_union : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.union := by
  unfold Axiom.union
  simp
  intro x
  exact ⟨ZFSet.sUnion x, fun z => by simp⟩

lemma sat_power : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.power := by
  unfold Axiom.power
  simp [isSubsetOf]
  intro x
  refine ⟨ZFSet.powerset x, fun z => ?_⟩
  rw [ZFSet.mem_powerset]
  exact ⟨fun h w hw => h hw, fun h w hw => h w hw⟩

lemma sat_infinity : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.infinity := by
  unfold Axiom.infinity
  simp [isEmpty, isSucc]
  refine ⟨ZFSet.omega, fun e he => ?_, fun x hx x' hx' => ?_⟩
  · have : e = ∅ := ZFSet.eq_empty e |>.2 he
    subst this
    exact ZFSet.omega_zero
  · have : x' = insert x x := ZFSet.ext fun z => by rw [hx' z, ZFSet.mem_insert_iff]
    subst this
    exact ZFSet.omega_succ hx

lemma sat_foundation : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0})
    (Empty.elim : Empty → ZFSet.{0}) Axiom.foundation := by
  unfold Axiom.foundation
  simp [isNonempty]
  intro x y hy
  have hne : x ≠ ∅ := fun h => by rw [h] at hy; exact ZFSet.notMem_empty y hy
  obtain ⟨w, hw, hint⟩ := ZFSet.regularity x hne
  refine ⟨w, hw, fun z hz hzw => ?_⟩
  have : z ∈ x ∩ w := ZFSet.mem_inter.2 ⟨hz, hzw⟩
  rw [hint] at this
  exact ZFSet.notMem_empty z this

lemma sat_eq_refl : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.refl ℒₛₑₜ) := by
  unfold Theory.Eq.refl
  simp

lemma sat_eq_symm : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.symm ℒₛₑₜ) := by
  unfold Theory.Eq.symm
  simp

lemma sat_eq_trans : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.trans ℒₛₑₜ) := by
  unfold Theory.Eq.trans
  simp

lemma sat_funcExt {k : ℕ} (f : (ℒₛₑₜ).Func k) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Theory.Eq.funcExt f) := (f : Empty).elim

lemma sat_relExt_eq : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.eq) := by
  unfold Theory.Eq.relExt
  simp [allClosure, Matrix.conj, Matrix.vecTail, Fin.addCast, Fin.addNat, Fin.castLE]

lemma sat_relExt_mem : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    (Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.mem) := by
  unfold Theory.Eq.relExt
  simp [allClosure, Matrix.conj, Matrix.vecTail, Fin.addCast, Fin.addNat, Fin.castLE]

lemma sat_eqAxiom : ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ,
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) φ := by
  intro φ h
  cases h with
  | refl => exact sat_eq_refl
  | symm => exact sat_eq_symm
  | trans => exact sat_eq_trans
  | funcExt f => exact sat_funcExt f
  | relExt r =>
    cases r with
    | eq => exact sat_relExt_eq
    | mem => exact sat_relExt_mem

lemma sat_choice : exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
    Axiom.choice := by
  unfold Axiom.choice
  simp [isNonempty, Semiformula.existsUnique]
  intro 𝓧 hne hdis
  refine ⟨ZFSet.sep (fun x => ∃ X ∈ 𝓧, x = Classical.epsilon (fun y => y ∈ X)) (ZFSet.sUnion 𝓧),
    fun X hX => ?_⟩
  have hchX : Classical.epsilon (fun y => y ∈ X) ∈ X := Classical.epsilon_spec (hne X hX)
  refine ⟨Classical.epsilon (fun y => y ∈ X),
    ⟨ZFSet.mem_sep.2 ⟨ZFSet.mem_sUnion.2 ⟨X, hX, hchX⟩, X, hX, rfl⟩, hchX⟩, ?_⟩
  intro z hzC hzX
  obtain ⟨_, X', hX', rfl⟩ := ZFSet.mem_sep.1 hzC
  have hX'mem : Classical.epsilon (fun y => y ∈ X') ∈ X' := Classical.epsilon_spec (hne X' hX')
  have := hdis X hX X' hX' (Classical.epsilon (fun y => y ∈ X')) hzX hX'mem
  subst this
  rfl

lemma tval_toEmpty {n : ℕ} (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0}) (ε0 : Empty → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅) :
    exTv.choose e ε0 (t.toEmpty h) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar e ε0 i).trans (tv_bvar e ε i).symm
  | fvar x => exact absurd h (by simp [Semiterm.freeVariables])
  | func f v => exact (f : Empty).elim

lemma ev_toEmpty {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) :
    ∀ (h : φ.freeVariables = ∅) (e : Fin n → ZFSet.{0}) (ε : ℕ → ZFSet.{0})
      (ε0 : Empty → ZFSet.{0}),
    exEv.choose e ε0 (φ.toEmpty h) ↔ exEv.choose e ε φ := by
  induction φ with
  | verum =>
    intro h e ε ε0
    show exEv.choose e ε0 Semiformula.verum ↔ _
    rw [ev_verum_c, ev_verum_c]
  | falsum =>
    intro h e ε ε0
    show exEv.choose e ε0 Semiformula.falsum ↔ _
    rw [ev_falsum_c, ev_falsum_c]
  | rel r v =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.rel r _) ↔ _
    exact ev_rel_congr r _ _ _ _ _ _ (fun i => tval_toEmpty e ε ε0 (v i) _)
  | nrel r v =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.nrel r _) ↔ _
    rw [ev_nrel_c, ev_nrel_c]
    exact not_congr (ev_rel_congr r _ _ _ _ _ _ (fun i => tval_toEmpty e ε ε0 (v i) _))
  | and φ ψ ih1 ih2 =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.and (φ.toEmpty _) (ψ.toEmpty _)) ↔ _
    rw [ev_and_c, ev_and_c]
    exact and_congr (ih1 _ e ε ε0) (ih2 _ e ε ε0)
  | or φ ψ ih1 ih2 =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.or (φ.toEmpty _) (ψ.toEmpty _)) ↔ _
    rw [ev_or_c, ev_or_c]
    exact or_congr (ih1 _ e ε ε0) (ih2 _ e ε ε0)
  | all φ ih =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.all (φ.toEmpty _)) ↔ _
    rw [ev_all_c, ev_all_c]
    exact forall_congr' fun d => ih h _ ε ε0
  | exs φ ih =>
    intro h e ε ε0
    show exEv.choose e ε0 (Semiformula.exs (φ.toEmpty _)) ↔ _
    rw [ev_exs_c, ev_exs_c]
    exact exists_congr fun d => ih h _ ε ε0

lemma ev_allClosure : ∀ {m : ℕ} (ψ : Semiformula ℒₛₑₜ ℕ m) (ε : ℕ → ZFSet.{0}),
    (∀ w : Fin m → ZFSet.{0}, exEv.choose w ε ψ) →
      exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε (∀¹* ψ)
  | 0, ψ, ε, h => h _
  | m + 1, ψ, ε, h => ev_allClosure (m := m) (∀¹ ψ) ε
      (fun w => (ev_all_c w ε ψ).2 fun d => h (Matrix.vecCons d w))

lemma fixitr_fvar (n m x : ℕ) :
    Rew.fixitr n m (Semiterm.fvar x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then Semiterm.bvar (Fin.natAdd n ⟨x, h⟩) else Semiterm.fvar (x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m (Semiterm.fvar x)) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl

lemma ev_fixitr (m : ℕ) (φ : Semiproposition ℒₛₑₜ 0) (w : Fin (0 + m) → ZFSet.{0})
    (ε : ℕ → ZFSet.{0}) :
    exEv.choose w ε (Rew.fixitr 0 m ▹ φ) ↔
      exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0})
        (fun x => if h : x < m then w ⟨x, by omega⟩ else ε (x - m)) φ := by
  show exEv.choose w ε (Semiformula.rewAux (Rew.fixitr 0 m) φ) ↔ _
  have h1 : (fun x => exTv.choose w ε
      (Rew.fixitr 0 m (Semiterm.fvar x) : Semiterm ℒₛₑₜ ℕ (0 + m))) =
      (fun x => if h : x < m then w ⟨x, by omega⟩ else ε (x - m)) := by
    funext x
    rw [fixitr_fvar]
    by_cases hx : x < m
    · simp only [dif_pos hx, tv_bvar]
      congr 1
      exact Fin.ext (by simp)
    · simp only [dif_neg hx, tv_fvar]
  exact (ev_rew φ (Rew.fixitr 0 m) w ε).trans (ev_congr φ (Subsingleton.elim _ _) h1)

lemma sat_univCl (φ : Proposition ℒₛₑₜ)
    (h : ∀ ε : ℕ → ZFSet.{0}, exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) ε φ) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Semiformula.univCl φ) := by
  unfold Semiformula.univCl
  rw [ev_toEmpty _ _ _ (fun _ => (∅ : ZFSet.{0}))]
  unfold Semiformula.univCl'
  apply ev_allClosure
  intro w
  rw [ev_fixitr]
  exact h _

lemma sat_sep (φ : SetTheorySemiproposition 1) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Axiom.separationSchema φ) := by
  unfold Axiom.separationSchema
  apply sat_univCl
  intro ε
  simp
  exact fun x => ⟨_, fun z => ZFSet.mem_sep⟩

lemma sat_rep (φ : SetTheorySemiproposition 2) :
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0})
      (Axiom.replacementSchema φ) := by
  unfold Axiom.replacementSchema
  apply sat_univCl
  intro ε
  have key : ∀ (a b : ZFSet.{0}) (f : Fin 2 → ZFSet.{0}), f 0 = a → f 1 = b →
      (exEv.choose f ε φ ↔ exEv.choose ![a, b] ε φ) := by
    intro a b f h0 h1
    have : f = ![a, b] := by
      funext i; refine Fin.cases h0 (fun j => ?_) i
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj; exact h1
    rw [this]
  simp only [ev_imp', ev_all', ev_exs', ev_iff', ev_bexsMem, ev_mem', ev_subst', tval_bvar,
    Semiformula.existsUnique, ev_and', ev_eq']
  intro hfun X
  have hfun' : ∀ x, ∃ y, exEv.choose ![x, y] ε φ ∧ ∀ z, exEv.choose ![x, z] ε φ → z = y := by
    intro x
    obtain ⟨y, hy, huniq⟩ := hfun x
    exact ⟨y, (key x y _ (by simp) (by simp)).1 hy,
      fun z hz => huniq z ((key x z _ (by simp) (by simp)).2 hz)⟩
  let F : ZFSet.{0} → ZFSet.{0} := fun x => Classical.choose (hfun' x)
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
  refine ⟨ZFSet.image F X, fun y => ?_⟩
  show y ∈ ZFSet.image F X ↔ ∃ d ∈ X, _
  rw [ZFSet.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (key x (F x) _ (by simp) (by simp)).2 (Classical.choose_spec (hfun' x)).1⟩
  · rintro ⟨x, hx, hP⟩
    refine ⟨x, hx, ?_⟩
    exact ((Classical.choose_spec (hfun' x)).2 y ((key x y _ (by simp) (by simp)).1 hP)).symm

/-- `ZFSet` satisfies every axiom of the formalized ZFC. -/
theorem zfsetModel : ∀ ψ ∈ 𝗭𝗙𝗖,
    exEv.choose (Fin.elim0 : Fin 0 → ZFSet.{0}) (Empty.elim : Empty → ZFSet.{0}) ψ := by
  intro ψ h
  rcases h with h | h
  · cases h with
    | axiom_of_equality _ hφ => exact sat_eqAxiom _ hφ
    | axiom_of_empty_set => exact sat_empty
    | axiom_of_extentionality => exact sat_ext
    | axiom_of_pairing => exact sat_pairing
    | axiom_of_union => exact sat_union
    | axiom_of_power_set => exact sat_power
    | axiom_of_infinity => exact sat_infinity
    | axiom_of_foundation => exact sat_foundation
    | axiom_of_separation φ => exact sat_sep φ
    | axiom_of_replacement φ => exact sat_rep φ
  · have h' : ψ = Axiom.choice := h
    subst h'
    exact sat_choice


end OMA.R_Constant14_c14_ge_4_R1

-- Reused from proofs/Constant14.c14_ge_4.R1.H1.lean at 1dbce226fbc8adc1c5c30347b7adb92746bacdfc.

/-!
# Proof of `Constant14.c14_ge_4.R1.H1` (Sigma-1 Completeness of `Constant14.halts` in `𝗭𝗙𝗖`)

We prove that for every halting two-symbol Turing machine `M` (for arbitrary `n` with `[NeZero n]`),
`FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)`.

1. **Stage 1 (`C14Completeness`):** Gödel's Completeness Theorem for `FFL.FirstOrder.Derivation`
   over `ℒₛₑₜ` via a Henkin maximal consistent witness extension and quotienting by `req` to obtain
   a normal model `(V, mem) ⊨ 𝗭𝗙𝗖`.
2. **Stage 2 (`C14Stage2`):** Semantic evaluation of `Constant14.halts M` in an arbitrary model
   `(V, mem) ⊨ 𝗭𝗙𝗖` using finite induction along the halting execution trace of `M`.
-/

namespace C14Completeness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/- ## 1. Direct Tarski semantics on arbitrary `(V, req, rmem)` -/

def tvRaw {V : Type} {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm ℒₛₑₜ ξ n → V
  | Semiterm.bvar i => e i
  | Semiterm.fvar x => ε x
  | Semiterm.func f _ => (f : Empty).elim

def evalRaw {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, Semiformula.verum => True
  | _, _, _, Semiformula.falsum => False
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => req (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => rmem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => ¬ req (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => ¬ rmem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.and φ ψ => evalRaw req rmem e ε φ ∧ evalRaw req rmem e ε ψ
  | _, e, ε, Semiformula.or φ ψ => evalRaw req rmem e ε φ ∨ evalRaw req rmem e ε ψ
  | _, e, ε, Semiformula.all φ => ∀ d : V, evalRaw req rmem (d :> e) ε φ
  | _, e, ε, Semiformula.exs φ => ∃ d : V, evalRaw req rmem (d :> e) ε φ

abbrev evalM {V : Type} (mem : V → V → Prop) {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) : Prop :=
  evalRaw (V := V) Eq mem e ε φ

lemma evalRaw_neg {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      evalRaw req rmem e ε (∼φ) ↔ ¬ evalRaw req rmem e ε φ
  | _, _, _, Semiformula.verum => by simp [evalRaw, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, Semiformula.falsum => by simp [evalRaw, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, Semiformula.rel Language.Set.Rel.eq _ => Iff.rfl
  | _, _, _, Semiformula.rel Language.Set.Rel.mem _ => Iff.rfl
  | _, _, _, Semiformula.nrel Language.Set.Rel.eq _ => by
      change _ ↔ ¬ ¬ _; exact not_not.symm
  | _, _, _, Semiformula.nrel Language.Set.Rel.mem _ => by
      change _ ↔ ¬ ¬ _; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change evalRaw req rmem e ε (∼φ) ∨ evalRaw req rmem e ε (∼ψ) ↔
        ¬ (evalRaw req rmem e ε φ ∧ evalRaw req rmem e ε ψ)
      rw [evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change evalRaw req rmem e ε (∼φ) ∧ evalRaw req rmem e ε (∼ψ) ↔
        ¬ (evalRaw req rmem e ε φ ∨ evalRaw req rmem e ε ψ)
      rw [evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change (∃ d, evalRaw req rmem (d :> e) ε (∼φ)) ↔ ¬ ∀ d, evalRaw req rmem (d :> e) ε φ
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change (∀ d, evalRaw req rmem (d :> e) ε (∼φ)) ↔ ¬ ∃ d, evalRaw req rmem (d :> e) ε φ
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_exists.symm

lemma tvRaw_rew {V : Type} {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    tvRaw e ε (ω t) = tvRaw (fun i => tvRaw e ε (ω #i)) (fun x => tvRaw e ε (ω &x)) t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact (f : Empty).elim

lemma tvRaw_bShift {V : Type} {ξ : Type*} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    tvRaw (d :> e) ε (Rew.bShift t) = tvRaw e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact (f : Empty).elim

lemma evalRaw_congr {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n),
      e₁ = e₂ → ε₁ = ε₂ → (evalRaw req rmem e₁ ε₁ φ ↔ evalRaw req rmem e₂ ε₂ φ) := by
  intro n e₁ e₂ ε₁ ε₂ φ he hε
  subst he hε; rfl

lemma evalRaw_rew {V : Type} (req rmem : V → V → Prop) {ξ₁ ξ₂ : Type*} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      evalRaw req rmem e ε (ω ▹ φ) ↔
        evalRaw req rmem (fun i => tvRaw e ε (ω #i)) (fun x => tvRaw e ε (ω &x)) φ
  | _, _, _, _, _, Semiformula.verum => Iff.rfl
  | _, _, _, _, _, Semiformula.falsum => Iff.rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change req (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change rmem (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change ¬ req (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change ¬ rmem (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.and φ ψ =>
      and_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ =>
      or_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change (∀ d, evalRaw req rmem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine forall_congr' fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          change tvRaw (d :> e) ε (Rew.bShift (ω #i)) = tvRaw e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change tvRaw (d :> e) ε (Rew.bShift (ω &x)) = tvRaw e ε (ω &x)
        exact tvRaw_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change (∃ d, evalRaw req rmem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine exists_congr fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          change tvRaw (d :> e) ε (Rew.bShift (ω #i)) = tvRaw e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change tvRaw (d :> e) ε (Rew.bShift (ω &x)) = tvRaw e ε (ω &x)
        exact tvRaw_bShift d e ε _

/- ## 2. Basic syntactic properties of `Semiformula` and `Rew` -/

lemma neg_neg_formula {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), ∼(∼φ) = φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change Semiformula.and (∼(∼φ)) (∼(∼ψ)) = Semiformula.and φ ψ
      rw [neg_neg_formula φ, neg_neg_formula ψ]
  | _, Semiformula.or φ ψ => by
      change Semiformula.or (∼(∼φ)) (∼(∼ψ)) = Semiformula.or φ ψ
      rw [neg_neg_formula φ, neg_neg_formula ψ]
  | _, Semiformula.all φ => by
      change Semiformula.all (∼(∼φ)) = Semiformula.all φ
      rw [neg_neg_formula φ]
  | _, Semiformula.exs φ => by
      change Semiformula.exs (∼(∼φ)) = Semiformula.exs φ
      rw [neg_neg_formula φ]

lemma rew_ext {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂}
    (hb : ∀ i : Fin n₁, ω₁ #i = ω₂ #i) (hf : ∀ x : ξ₁, ω₁ &x = ω₂ &x) : ω₁ = ω₂ := by
  rcases ω₁ with ⟨f₁, _⟩
  rcases ω₂ with ⟨f₂, _⟩
  congr 1
  funext t
  cases t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f _ => exact (f : Empty).elim

lemma rew_q_comp {ξ₁ ξ₂ ξ₃ : Type*} {n₁ n₂ n₃ : ℕ}
    (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) :
    (ω₂.comp ω₁).q = ω₂.q.comp ω₁.q := by
  apply rew_ext
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Rew.bShift (ω₂ (ω₁ #i)) = ω₂.q (Rew.bShift (ω₁ #i))
      cases ω₁ #i with
      | bvar j => rfl
      | fvar x => rfl
      | func f _ => exact (f : Empty).elim
  · intro x
    change Rew.bShift (ω₂ (ω₁ &x)) = ω₂.q (Rew.bShift (ω₁ &x))
    cases ω₁ &x with
    | bvar j => rfl
    | fvar y => rfl
    | func f _ => exact (f : Empty).elim

lemma rew_comp {ξ₁ ξ₂ ξ₃ : Type*} :
    ∀ {n₁ n₂ n₃ : ℕ} (ω₂ : Rew ℒₛₑₜ ξ₂ n₂ ξ₃ n₃) (ω₁ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      ω₂ ▹ (ω₁ ▹ φ) = (ω₂.comp ω₁) ▹ φ
  | _, _, _, _, _, Semiformula.verum => rfl
  | _, _, _, _, _, Semiformula.falsum => rfl
  | _, _, _, _, _, Semiformula.rel _ _ => rfl
  | _, _, _, _, _, Semiformula.nrel _ _ => rfl
  | _, _, _, ω₂, ω₁, Semiformula.and φ ψ => by
      change (ω₂ ▹ (ω₁ ▹ φ)) ⋏ (ω₂ ▹ (ω₁ ▹ ψ)) = _
      rw [rew_comp ω₂ ω₁ φ, rew_comp ω₂ ω₁ ψ]; rfl
  | _, _, _, ω₂, ω₁, Semiformula.or φ ψ => by
      change (ω₂ ▹ (ω₁ ▹ φ)) ⋎ (ω₂ ▹ (ω₁ ▹ ψ)) = _
      rw [rew_comp ω₂ ω₁ φ, rew_comp ω₂ ω₁ ψ]; rfl
  | _, _, _, ω₂, ω₁, Semiformula.all φ => by
      change ∀¹ (ω₂.q ▹ (ω₁.q ▹ φ)) = ∀¹ ((ω₂.comp ω₁).q ▹ φ)
      rw [rew_comp ω₂.q ω₁.q φ, rew_q_comp]
  | _, _, _, ω₂, ω₁, Semiformula.exs φ => by
      change ∃¹ (ω₂.q ▹ (ω₁.q ▹ φ)) = ∃¹ ((ω₂.comp ω₁).q ▹ φ)
      rw [rew_comp ω₂.q ω₁.q φ, rew_q_comp]

lemma rew_id_q {ξ : Type*} (n : ℕ) :
    (Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q = Rew.id := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; rfl

lemma rew_id_eq {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n), Rew.id ▹ φ = φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change (Rew.id ▹ φ) ⋏ (Rew.id ▹ ψ) = φ ⋏ ψ
      rw [rew_id_eq φ, rew_id_eq ψ]
  | _, Semiformula.or φ ψ => by
      change (Rew.id ▹ φ) ⋎ (Rew.id ▹ ψ) = φ ⋎ ψ
      rw [rew_id_eq φ, rew_id_eq ψ]
  | n, Semiformula.all φ => by
      change ∀¹ ((Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q ▹ φ) = ∀¹ φ
      rw [rew_id_q n, rew_id_eq φ]
  | n, Semiformula.exs φ => by
      change ∃¹ ((Rew.id (L := ℒₛₑₜ) (ξ := ξ) (n := n)).q ▹ φ) = ∃¹ φ
      rw [rew_id_q n, rew_id_eq φ]

lemma rew_term_congr_fv {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] {n₁ n₂ : ℕ}
    {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂} (t : Semiterm ℒₛₑₜ ξ₁ n₁)
    (hb : ∀ i : Fin n₁, ω₁ #i = ω₂ #i)
    (hf : ∀ x ∈ t.freeVariables, ω₁ &x = ω₂ &x) : ω₁ t = ω₂ t := by
  cases t with
  | bvar i => exact hb i
  | fvar x => exact hf x (by simp [Semiterm.freeVariables])
  | func f _ => exact (f : Empty).elim

lemma rew_congr_fv {ξ₁ ξ₂ : Type*} [DecidableEq ξ₁] :
    ∀ {n₁ n₂ : ℕ} {ω₁ ω₂ : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂} (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      (∀ i : Fin n₁, ω₁ #i = ω₂ #i) →
      (∀ x ∈ φ.freeVariables, ω₁ &x = ω₂ &x) →
      ω₁ ▹ φ = ω₂ ▹ φ
  | _, _, _, _, Semiformula.verum, _, _ => rfl
  | _, _, _, _, Semiformula.falsum, _, _ => rfl
  | _, _, _, _, Semiformula.rel r v, hb, hf => by
      change Semiformula.rel r _ = Semiformula.rel r _
      congr 1; funext j
      exact rew_term_congr_fv (v j) hb fun x hx =>
        hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
  | _, _, _, _, Semiformula.nrel r v, hb, hf => by
      change Semiformula.nrel r _ = Semiformula.nrel r _
      congr 1; funext j
      exact rew_term_congr_fv (v j) hb fun x hx =>
        hf x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
  | _, _, _, _, Semiformula.and φ ψ, hb, hf => by
      change (_ ▹ φ) ⋏ (_ ▹ ψ) = (_ ▹ φ) ⋏ (_ ▹ ψ)
      rw [rew_congr_fv φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)),
          rew_congr_fv ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx))]
  | _, _, _, _, Semiformula.or φ ψ, hb, hf => by
      change (_ ▹ φ) ⋎ (_ ▹ ψ) = (_ ▹ φ) ⋎ (_ ▹ ψ)
      rw [rew_congr_fv φ hb (fun x hx => hf x (Finset.mem_union_left _ hx)),
          rew_congr_fv ψ hb (fun x hx => hf x (Finset.mem_union_right _ hx))]
  | _, _, ω₁, ω₂, Semiformula.all φ, hb, hf => by
      change ∀¹ (ω₁.q ▹ φ) = ∀¹ (ω₂.q ▹ φ)
      congr 1
      refine rew_congr_fv φ ?_ ?_
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => change Rew.bShift (ω₁ #i) = Rew.bShift (ω₂ #i); rw [hb i]
      · intro x hx
        change Rew.bShift (ω₁ &x) = Rew.bShift (ω₂ &x); rw [hf x hx]
  | _, _, ω₁, ω₂, Semiformula.exs φ, hb, hf => by
      change ∃¹ (ω₁.q ▹ φ) = ∃¹ (ω₂.q ▹ φ)
      congr 1
      refine rew_congr_fv φ ?_ ?_
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => change Rew.bShift (ω₁ #i) = Rew.bShift (ω₂ #i); rw [hb i]
      · intro x hx
        change Rew.bShift (ω₁ &x) = Rew.bShift (ω₂ &x); rw [hf x hx]

def complexity {ξ : Type*} : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ξ n → ℕ
  | _, Semiformula.verum => 0
  | _, Semiformula.falsum => 0
  | _, Semiformula.rel _ _ => 0
  | _, Semiformula.nrel _ _ => 0
  | _, Semiformula.and φ ψ => complexity φ + complexity ψ + 1
  | _, Semiformula.or φ ψ => complexity φ + complexity ψ + 1
  | _, Semiformula.all φ => complexity φ + 1
  | _, Semiformula.exs φ => complexity φ + 1

lemma complexity_neg {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n),
    complexity (∼φ) = complexity φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.or φ ψ => by
      change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.all φ => by
      change complexity (∼φ) + 1 = complexity φ + 1
      rw [complexity_neg φ]
  | _, Semiformula.exs φ => by
      change complexity (∼φ) + 1 = complexity φ + 1
      rw [complexity_neg φ]

lemma complexity_rew {ξ₁ ξ₂ : Type*} :
    ∀ {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      complexity (ω ▹ φ) = complexity φ
  | _, _, _, Semiformula.verum => rfl
  | _, _, _, Semiformula.falsum => rfl
  | _, _, _, Semiformula.rel _ _ => rfl
  | _, _, _, Semiformula.nrel _ _ => rfl
  | _, _, ω, Semiformula.and φ ψ => by
      change complexity (ω ▹ φ) + complexity (ω ▹ ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.or φ ψ => by
      change complexity (ω ▹ φ) + complexity (ω ▹ ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.all φ => by
      change complexity (ω.q ▹ φ) + 1 = complexity φ + 1
      rw [complexity_rew ω.q φ]
  | _, _, ω, Semiformula.exs φ => by
      change complexity (ω.q ▹ φ) + 1 = complexity φ + 1
      rw [complexity_rew ω.q φ]

lemma fv_lt_fvSup {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) {x : ℕ} (hx : x ∈ φ.freeVariables) :
    x < φ.fvSup := by
  unfold Semiformula.fvSup
  have hne : φ.freeVariables.Nonempty := ⟨x, hx⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [hm]
  exact Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

lemma rew_emb_q (m : ℕ) :
    (Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q = Rew.emb := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; exact x.elim

lemma freeVariables_emb {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (Rewriting.emb φ : Semiproposition ℒₛₑₜ n).freeVariables = ∅ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hvi : v i with
    | bvar j =>
      simp only [Function.comp_apply, hvi] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact (f : Empty).elim
  | nrel r v =>
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    cases hvi : v i with
    | bvar j =>
      simp only [Function.comp_apply, hvi] at hi
      exact Finset.notMem_empty x hi
    | fvar y => exact y.elim
    | func f _ => exact (f : Empty).elim
  | and φ ψ ih1 ih2 =>
    change (Rewriting.emb φ).freeVariables ∪ (Rewriting.emb ψ).freeVariables = ∅
    rw [ih1, ih2]; rfl
  | or φ ψ ih1 ih2 =>
    change (Rewriting.emb φ).freeVariables ∪ (Rewriting.emb ψ).freeVariables = ∅
    rw [ih1, ih2]; rfl
  | @all m φ ih =>
    change ((Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q ▹ φ).freeVariables = ∅
    rw [rew_emb_q m]; exact ih
  | @exs m φ ih =>
    change ((Rew.emb (L := ℒₛₑₜ) (o := Empty) (ξ := ℕ) (n := m)).q ▹ φ).freeVariables = ∅
    rw [rew_emb_q m]; exact ih

lemma freeVariables_neg {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) :
    (∼φ).freeVariables = φ.freeVariables := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel _ _ => rfl
  | nrel _ _ => rfl
  | and φ ψ ih1 ih2 =>
    change (∼φ).freeVariables ∪ (∼ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables
    rw [ih1, ih2]
  | or φ ψ ih1 ih2 =>
    change (∼φ).freeVariables ∪ (∼ψ).freeVariables = φ.freeVariables ∪ ψ.freeVariables
    rw [ih1, ih2]
  | all φ ih => exact ih
  | exs φ ih => exact ih

lemma neg_map {α : Type*} [Tilde α] (A : Multiset α) : ∼A = A.map (∼·) := rfl
lemma atom_eq {α : Type*} (a : α) : ⦃a⦄ = {a} := rfl
lemma neg_exs (ψ : Semiproposition ℒₛₑₜ 1) : ∼(∃¹ ψ) = ∀¹ (∼ψ) := rfl
lemma neg_all (ψ : Semiproposition ℒₛₑₜ 1) : ∼(∀¹ ψ) = ∃¹ (∼ψ) := rfl
lemma neg_and (φ ψ : Proposition ℒₛₑₜ) : ∼(φ ⋏ ψ) = ∼φ ⋎ ∼ψ := rfl
lemma neg_or (φ ψ : Proposition ℒₛₑₜ) : ∼(φ ⋎ ψ) = ∼φ ⋏ ∼ψ := rfl

/- ## 3. Derivation constructors: renaming, fresh universal generalization, excluded middle -/

def fvarMap (f : ℕ → ℕ) {n : ℕ} : SyntacticRew ℒₛₑₜ n n :=
  Rew.map id f

lemma fvarMap_q (f : ℕ → ℕ) (n : ℕ) : (fvarMap f (n := n)).q = fvarMap f (n := n + 1) := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; rfl

noncomputable def deriv_fvarMap (f : ℕ → ℕ) {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    Derivation (Γ.map (fvarMap f ▹ ·)) := by
  induction d generalizing f with
  | identity r v =>
    have heq : (⦃Semiformula.rel r v, Semiformula.nrel r v⦄ : Sequent ℒₛₑₜ).map (fvarMap f ▹ ·) =
        ⦃Semiformula.rel r (fvarMap f ∘ v), Semiformula.nrel r (fvarMap f ∘ v)⦄ := by
      simp [atom_eq]; rfl
    rw [heq]
    exact Derivation.identity r (fvarMap f ∘ v)
  | @cut Γ φ Δ d1 d2 ih1 ih2 =>
    have h1 := ih1 f
    have h2 := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    have hneg : fvarMap f ▹ (∼φ) = ∼(fvarMap f ▹ φ) := (Semiformula.rew (fvarMap f)).map_neg' φ
    rw [hneg] at h2
    exact Derivation.cut h1 h2
  | contraction d hsub ih =>
    exact Derivation.contraction (ih f) (Multiset.map_subset_map hsub)
  | verum =>
    have heq : (⦃⊤⦄ : Sequent ℒₛₑₜ).map (fvarMap f ▹ ·) = ⦃⊤⦄ := by simp [atom_eq]; rfl
    rw [heq]
    exact Derivation.verum
  | or d ih =>
    have h := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    exact Derivation.or h
  | and d1 d2 ih1 ih2 =>
    have h1 := ih1 f
    have h2 := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    exact Derivation.and h1 h2
  | @all Γ φ d ih =>
    let f' : ℕ → ℕ := Nat.cases 0 (fun k => f k + 1)
    have h := ih f'
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hshift : Γ⁺.map (fvarMap f' ▹ ·) = Rewriting.shifts (Γ.map (fvarMap f ▹ ·)) := by
      simp only [Rewriting.shifts, Multiset.map_map]
      congr 1; funext ψ
      change fvarMap f' ▹ (Rew.shift ▹ ψ) = Rew.shift ▹ (fvarMap f ▹ ψ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 0 0 => ω ▹ ψ)
        (rew_ext (fun i => Fin.elim0 i) (fun _ => rfl))
    have hfree : fvarMap f' ▹ φ.free = (fvarMap f ▹ φ).free := by
      change fvarMap f' ▹ (Rew.free ▹ φ) = Rew.free ▹ (fvarMap f ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
    rw [hshift, hfree] at h
    have hall : fvarMap f ▹ (∀¹ φ) = ∀¹ (fvarMap f ▹ φ) := by
      change ∀¹ ((fvarMap f).q ▹ φ) = ∀¹ (fvarMap f ▹ φ)
      rw [fvarMap_q]
    rw [hall]
    exact Derivation.all h
  | @exs Γ φ t d ih =>
    have h := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hsubst : fvarMap f ▹ (φ/[t]) = (fvarMap f ▹ φ)/[fvarMap f t] := by
      change fvarMap f ▹ (Rew.subst ![t] ▹ φ) = Rew.subst ![fvarMap f t] ▹ (fvarMap f ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl) (fun _ => rfl))
    rw [hsubst] at h
    have hexs : fvarMap f ▹ (∃¹ φ) = ∃¹ (fvarMap f ▹ φ) := by
      change ∃¹ ((fvarMap f).q ▹ φ) = ∃¹ (fvarMap f ▹ φ)
      rw [fvarMap_q]
    rw [hexs]
    exact Derivation.exs h

noncomputable def deriv_all_of_fresh {Γ : Sequent ℒₛₑₜ} {φ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hΓ : ∀ ψ ∈ Γ, c ∉ ψ.freeVariables) (hφ : c ∉ φ.freeVariables)
    (d : Derivation (Γ + ⦃φ/[&c]⦄)) : Derivation (Γ + ⦃∀¹ φ⦄) := by
  let f : ℕ → ℕ := fun k => if k = c then 0 else k + 1
  have hd := deriv_fvarMap f d
  simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at hd
  have hΓ' : Γ.map (fvarMap f ▹ ·) = Γ⁺ := by
    unfold Rewriting.shifts
    apply Multiset.map_congr rfl
    intro ψ hψ
    refine rew_congr_fv ψ (fun i => Fin.elim0 i) ?_
    intro x hx
    have hxc : x ≠ c := fun h => hΓ ψ hψ (h ▸ hx)
    change &(if x = c then 0 else x + 1) = &(x + 1)
    rw [if_neg hxc]
  have hφ' : fvarMap f ▹ (φ/[&c]) = φ.free := by
    change fvarMap f ▹ (Rew.subst ![&c] ▹ φ) = Rew.free ▹ φ
    rw [rew_comp]
    refine rew_congr_fv φ ?_ ?_
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change &(if c = c then 0 else c + 1) = &0
      rw [if_pos rfl]
    · intro x hx
      have hxc : x ≠ c := fun h => hφ (h ▸ hx)
      change &(if x = c then 0 else x + 1) = &(x + 1)
      rw [if_neg hxc]
  rw [hΓ', hφ'] at hd
  exact Derivation.all hd

noncomputable def deriv_em : ∀ (φ : Proposition ℒₛₑₜ), Derivation ⦃∼φ, φ⦄ := by
  intro φ
  suffices h : ∀ k : ℕ, ∀ φ : Proposition ℒₛₑₜ, complexity φ ≤ k → Derivation ⦃∼φ, φ⦄ from
    h (complexity φ) φ le_rfl
  intro k
  induction k with
  | zero =>
    intro φ hk
    cases φ with
    | verum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)
    | falsum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)
    | rel r v =>
      exact Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | nrel r v =>
      exact Derivation.identity r v
    | and _ _ => simp [complexity] at hk
    | or _ _ => simp [complexity] at hk
    | all _ => simp [complexity] at hk
    | exs _ => simp [complexity] at hk
  | succ k ih =>
    intro φ hk
    cases φ with
    | verum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)
    | falsum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)
    | rel r v =>
      exact Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | nrel r v => exact Derivation.identity r v
    | and ψ₁ ψ₂ =>
      simp only [complexity] at hk
      have d1 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₁⦄) :=
        Derivation.contraction (ih ψ₁ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl)
      have d2 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₂⦄) :=
        Derivation.contraction (ih ψ₂ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl)
      have dand : Derivation (⦃ψ₁ ⋏ ψ₂⦄ + ⦃∼ψ₁, ∼ψ₂⦄) :=
        Derivation.contraction (Derivation.and d1 d2) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with (rfl | rfl) | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl)
      have dor := Derivation.or dand
      exact Derivation.contraction dor (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | or ψ₁ ψ₂ =>
      simp only [complexity] at hk
      have d1 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₁⦄) :=
        Derivation.contraction (ih ψ₁ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Or.inl rfl))
      have d2 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₂⦄) :=
        Derivation.contraction (ih ψ₂ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Or.inr rfl))
      have dand : Derivation (⦃∼ψ₁ ⋏ ∼ψ₂⦄ + ⦃ψ₁, ψ₂⦄) :=
        Derivation.contraction (Derivation.and d1 d2) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with (rfl | rfl) | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl)
      exact Derivation.or dand
    | all ψ =>
      simp only [complexity] at hk
      have hcomp : complexity ψ.free ≤ k := by
        change complexity (Rew.free ▹ ψ) ≤ k
        rw [complexity_rew]; omega
      have d0 : Derivation ⦃∼ψ.free, ψ.free⦄ := ih ψ.free hcomp
      have hshift_subst : (Rew.shift.q ▹ (∼ψ))/[&0] = ∼ψ.free := by
        have h1 : ∼ψ.free = (∼ψ).free := ((Semiformula.rew Rew.free).map_neg' ψ).symm
        rw [h1]
        change Rew.subst ![&0] ▹ (Rew.shift.q ▹ (∼ψ)) = Rew.free ▹ (∼ψ)
        rw [rew_comp]
        exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ (∼ψ)) (rew_ext (fun i => by
          have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
      have d1 : Derivation (⦃ψ.free⦄ + ⦃(Rew.shift.q ▹ (∼ψ))/[&0]⦄) :=
        Derivation.contraction d0 (by
          rw [hshift_subst]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d2 : Derivation (⦃ψ.free⦄ + ⦃∃¹ (Rew.shift.q ▹ (∼ψ))⦄) := Derivation.exs d1
      have hshift_eq : ⦃∃¹ (∼ψ)⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ (∼ψ))⦄ := rfl
      have d3 : Derivation (⦃∃¹ (∼ψ)⦄⁺ + ⦃ψ.free⦄) :=
        Derivation.contraction d2 (by
          rw [hshift_eq]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      exact Derivation.all d3
    | exs ψ =>
      simp only [complexity] at hk
      have hcomp : complexity (∼ψ).free ≤ k := by
        change complexity (Rew.free ▹ (∼ψ)) ≤ k
        rw [complexity_rew, complexity_neg]; omega
      have d0 : Derivation ⦃∼(∼ψ).free, (∼ψ).free⦄ := ih (∼ψ).free hcomp
      have hneg_free : ∼(∼ψ).free = ψ.free := by
        have h1 : ∼(∼ψ).free = (∼(∼ψ)).free := ((Semiformula.rew Rew.free).map_neg' (∼ψ)).symm
        rw [h1, neg_neg_formula]
      have hshift_subst : (Rew.shift.q ▹ ψ)/[&0] = ψ.free := by
        change Rew.subst ![&0] ▹ (Rew.shift.q ▹ ψ) = Rew.free ▹ ψ
        rw [rew_comp]
        exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ ψ) (rew_ext (fun i => by
          have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
      have d1 : Derivation (⦃(∼ψ).free⦄ + ⦃(Rew.shift.q ▹ ψ)/[&0]⦄) :=
        Derivation.contraction d0 (by
          rw [hneg_free, hshift_subst]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d2 : Derivation (⦃(∼ψ).free⦄ + ⦃∃¹ (Rew.shift.q ▹ ψ)⦄) := Derivation.exs d1
      have hshift_eq : ⦃∃¹ ψ⦄⁺ = ⦃∃¹ (Rew.shift.q ▹ ψ)⦄ := rfl
      have d3 : Derivation (⦃∃¹ ψ⦄⁺ + ⦃(∼ψ).free⦄) :=
        Derivation.contraction d2 (by
          rw [hshift_eq]
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl)
      have d4 : Derivation (⦃∃¹ ψ⦄ + ⦃∀¹ (∼ψ)⦄) := Derivation.all d3
      exact Derivation.contraction d4 (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)

/- ## 4. Countability of `Proposition ℒₛₑₜ` -/

def encodeTerm {n : ℕ} : Semiterm ℒₛₑₜ ℕ n → ℕ
  | Semiterm.bvar i => Nat.pair 0 i.val
  | Semiterm.fvar x => Nat.pair 1 x
  | Semiterm.func f _ => (f : Empty).elim

lemma encodeTerm_injective {n : ℕ} : Function.Injective (encodeTerm (n := n)) := by
  intro t₁ t₂ h
  cases t₁ with
  | func f _ => exact (f : Empty).elim
  | bvar i =>
    cases t₂ with
    | func f _ => exact (f : Empty).elim
    | bvar j =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [Nat.unpair_pair] at h1
      exact congrArg Semiterm.bvar (Fin.ext h1)
    | fvar y =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).1) h
      simp only [Nat.unpair_pair] at h1
      omega
  | fvar x =>
    cases t₂ with
    | func f _ => exact (f : Empty).elim
    | bvar j =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).1) h
      simp only [Nat.unpair_pair] at h1
      omega
    | fvar y =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [Nat.unpair_pair] at h1
      exact congrArg Semiterm.fvar h1

def encodeFormula : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ℕ n → ℕ
  | _, Semiformula.verum => Nat.pair 0 0
  | _, Semiformula.falsum => Nat.pair 1 0
  | _, Semiformula.rel Language.Set.Rel.eq v => Nat.pair 2 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.rel Language.Set.Rel.mem v => Nat.pair 3 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.nrel Language.Set.Rel.eq v => Nat.pair 4 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.nrel Language.Set.Rel.mem v => Nat.pair 5 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.and φ ψ => Nat.pair 6 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | _, Semiformula.or φ ψ => Nat.pair 7 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | _, Semiformula.all φ => Nat.pair 8 (encodeFormula φ)
  | _, Semiformula.exs φ => Nat.pair 9 (encodeFormula φ)

lemma vec2_eq_of_encode {n : ℕ} {v₁ v₂ : Fin 2 → Semiterm ℒₛₑₜ ℕ n}
    (h : Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1)) =
      Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1))) : v₁ = v₂ := by
  have h0 : encodeTerm (v₁ 0) = encodeTerm (v₂ 0) := by
    have := congrArg (fun k => (Nat.unpair k).1) h; simpa [Nat.unpair_pair] using this
  have h1 : encodeTerm (v₁ 1) = encodeTerm (v₂ 1) := by
    have := congrArg (fun k => (Nat.unpair k).2) h; simpa [Nat.unpair_pair] using this
  funext i
  fin_cases i
  · exact encodeTerm_injective h0
  · exact encodeTerm_injective h1

def formulaTag {n : ℕ} : Semiformula ℒₛₑₜ ℕ n → ℕ
  | Semiformula.verum => 0
  | Semiformula.falsum => 1
  | Semiformula.rel Language.Set.Rel.eq _ => 2
  | Semiformula.rel Language.Set.Rel.mem _ => 3
  | Semiformula.nrel Language.Set.Rel.eq _ => 4
  | Semiformula.nrel Language.Set.Rel.mem _ => 5
  | Semiformula.and _ _ => 6
  | Semiformula.or _ _ => 7
  | Semiformula.all _ => 8
  | Semiformula.exs _ => 9

lemma unpair_fst_encodeFormula {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) :
    (Nat.unpair (encodeFormula φ)).1 = formulaTag φ := by
  cases φ with
  | rel r _ => cases r <;> simp [encodeFormula, formulaTag]
  | nrel r _ => cases r <;> simp [encodeFormula, formulaTag]
  | _ => simp [encodeFormula, formulaTag]

lemma encodeFormula_injective : ∀ {n : ℕ}, Function.Injective (encodeFormula (n := n)) := by
  intro n φ₁ φ₂ h
  induction φ₁ with
  | verum =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | verum => rfl
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | falsum =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | falsum => rfl
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | rel r₁ v₁ =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases r₁ with
    | eq =>
      cases φ₂ with
      | rel r₂ v₂ =>
        cases r₂ with
        | eq =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
        | mem => simp [formulaTag] at ht
      | nrel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | mem =>
      cases φ₂ with
      | rel r₂ v₂ =>
        cases r₂ with
        | eq => simp [formulaTag] at ht
        | mem =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
      | nrel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
  | nrel r₁ v₁ =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases r₁ with
    | eq =>
      cases φ₂ with
      | nrel r₂ v₂ =>
        cases r₂ with
        | eq =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
        | mem => simp [formulaTag] at ht
      | rel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
    | mem =>
      cases φ₂ with
      | nrel r₂ v₂ =>
        cases r₂ with
        | eq => simp [formulaTag] at ht
        | mem =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
      | rel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
  | and φ₁ ψ₁ ih1 ih2 =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | and φ₂ ψ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
        have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
      have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
      rw [ih1 ha, ih2 hb]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | or φ₁ ψ₁ ih1 ih2 =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | or φ₂ ψ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
        have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
      have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
      rw [ih1 ha, ih2 hb]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | all φ₁ ih =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | all φ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      rw [ih h2]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | exs φ₁ ih =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | exs φ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      rw [ih h2]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht

lemma exists_enum_prop : ∃ enum : ℕ → Proposition ℒₛₑₜ, Function.Surjective enum := by
  have : Countable (Proposition ℒₛₑₜ) := Function.Injective.countable encodeFormula_injective
  have : Nonempty (Proposition ℒₛₑₜ) := ⟨Semiformula.verum⟩
  exact exists_surjective_nat (Proposition ℒₛₑₜ)

/- ## 5. Henkin maximal consistent set construction -/

def Consistent (S : Set (Proposition ℒₛₑₜ)) : Prop :=
  ∀ A : Multiset (Proposition ℒₛₑₜ), (∀ φ ∈ A, φ ∈ S) → ¬ Nonempty (Derivation (∼A))

lemma consistent_mono {S₁ S₂ : Set (Proposition ℒₛₑₜ)} (h : S₁ ⊆ S₂) (h2 : Consistent S₂) :
    Consistent S₁ :=
  fun A hA => h2 A (fun φ hφ => h (hA φ hφ))

lemma consistent_base {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    Consistent ({∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}) := by
  intro A hA ⟨d⟩
  have hsplit : ∃ axms : Multiset (Sentence ℒₛₑₜ),
      (∀ ψ ∈ axms, ψ ∈ T) ∧ ∼A ⊆ (⦃σ⦄ + ∼axms).map Rewriting.emb := by
    clear d
    induction A using Multiset.induction_on with
    | empty =>
      refine ⟨0, by simp, by simp [neg_map]⟩
    | cons a s ih =>
      obtain ⟨axms, hax, hsub⟩ := ih (fun φ hφ => hA φ (Multiset.mem_cons_of_mem hφ))
      have ha := hA a (Multiset.mem_cons_self a s)
      rcases ha with rfl | ⟨ψ, hψT, rfl⟩
      · refine ⟨axms, hax, ?_⟩
        intro x hx
        rw [neg_map, Multiset.map_cons, Multiset.mem_cons] at hx
        rcases hx with rfl | hxs
        · rw [neg_neg_formula]
          rw [Multiset.map_add, atom_eq, Multiset.map_singleton, Multiset.mem_add]
          exact Or.inl (Multiset.mem_singleton_self _)
        · exact hsub hxs
      · refine ⟨ψ ::ₘ axms, ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact hψT
          · exact hax x hx'
        · intro x hx
          rw [neg_map, Multiset.map_cons, Multiset.mem_cons] at hx
          rcases hx with rfl | hxs
          · have hneg : ∼(Rewriting.emb ψ : Proposition ℒₛₑₜ) = Rewriting.emb (∼ψ) :=
              ((Semiformula.rew Rew.emb).map_neg' ψ).symm
            rw [hneg, Multiset.map_add, Multiset.mem_add]
            right
            rw [neg_map, Multiset.map_cons, Multiset.map_cons, Multiset.mem_cons]
            exact Or.inl rfl
          · have hmem := hsub hxs
            simp only [Multiset.map_add, Multiset.mem_add] at hmem ⊢
            rcases hmem with h1 | h2
            · exact Or.inl h1
            · right
              rw [neg_map, Multiset.map_cons, Multiset.map_cons, Multiset.mem_cons]
              exact Or.inr h2
  obtain ⟨axms, hax, hsub⟩ := hsplit
  exact hnp ⟨⟨axms, hax, Derivation.contraction d hsub⟩⟩

lemma consistent_union_witness {S : Set (Proposition ℒₛₑₜ)} {ψ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hcon : Consistent (S ∪ {∃¹ ψ}))
    (hfreshS : ∀ φ ∈ S, c ∉ φ.freeVariables)
    (hfreshψ : c ∉ ψ.freeVariables) :
    Consistent (S ∪ {∃¹ ψ, ψ/[&c]}) := by
  intro A hA ⟨d⟩
  let B := A.filter (fun φ => φ ∈ S)
  have hB_mem : ∀ φ ∈ B, φ ∈ S := fun φ hφ => (Multiset.mem_filter.mp hφ).2
  have hsub : ∼A ⊆ (∼B + ⦃∀¹ (∼ψ)⦄) + ⦃(∼ψ)/[&c]⦄ := by
    intro x hx
    obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
    have ha := hA a haA
    by_cases haS : a ∈ S
    · have haB : a ∈ B := Multiset.mem_filter.mpr ⟨haA, haS⟩
      have hnaB : ∼a ∈ ∼B := Multiset.mem_map.mpr ⟨a, haB, rfl⟩
      simp [atom_eq, hnaB]
    · rcases ha with h1 | (rfl | rfl)
      · exact (haS h1).elim
      · rw [neg_exs]; simp [atom_eq]
      · have hneg : ∼(ψ/[&c]) = (∼ψ)/[&c] :=
          ((Semiformula.rew (Rew.subst (![&c] : Fin 1 → Semiterm ℒₛₑₜ ℕ 0))).map_neg' ψ).symm
        rw [hneg]; simp [atom_eq]
  have d1 : Derivation ((∼B + ⦃∀¹ (∼ψ)⦄) + ⦃(∼ψ)/[&c]⦄) := Derivation.contraction d hsub
  have hfresh_ctx : ∀ φ ∈ ∼B + ⦃∀¹ (∼ψ)⦄, c ∉ φ.freeVariables := by
    intro φ hφ
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hφ
    rcases hφ with h1 | rfl
    · obtain ⟨b, hbB, rfl⟩ := Multiset.mem_map.mp h1
      rw [freeVariables_neg]
      exact hfreshS b (hB_mem b hbB)
    · exact (freeVariables_neg ψ) ▸ hfreshψ
  have hfresh_negψ : c ∉ (∼ψ).freeVariables := (freeVariables_neg ψ) ▸ hfreshψ
  have d2 : Derivation ((∼B + ⦃∀¹ (∼ψ)⦄) + ⦃∀¹ (∼ψ)⦄) :=
    deriv_all_of_fresh hfresh_ctx hfresh_negψ d1
  have d3 : Derivation (∼((∃¹ ψ) ::ₘ B)) := by
    refine Derivation.contraction d2 ?_
    intro x hx
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hx
    rw [neg_map, Multiset.map_cons, Multiset.mem_cons]
    rcases hx with (h1 | rfl) | rfl
    · exact Or.inr h1
    · exact Or.inl (neg_exs ψ).symm
    · exact Or.inl (neg_exs ψ).symm
  refine hcon ((∃¹ ψ) ::ₘ B) ?_ ⟨d3⟩
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hxB
  · exact Or.inr rfl
  · exact Or.inl (hB_mem x hxB)

noncomputable def henkinExtra (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ) :
    ℕ → Finset (Proposition ℒₛₑₜ)
  | 0 => ∅
  | k + 1 =>
    let E := henkinExtra S₀ enum k
    let φ := enum k
    if Consistent (S₀ ∪ (E : Set (Proposition ℒₛₑₜ)) ∪ {φ}) then
      match φ with
      | Semiformula.exs ψ =>
        let c := max ψ.fvSup (E.sup Semiformula.fvSup)
        insert (ψ/[&c]) (insert (Semiformula.exs ψ) E)
      | _ => insert φ E
    else E

lemma henkinExtra_mono (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ) :
    henkinExtra S₀ enum k ⊆ henkinExtra S₀ enum (k + 1) := by
  rw [henkinExtra]
  dsimp only
  split_ifs
  · intro x hx
    cases enum k <;> simp [hx]
  · exact Finset.Subset.refl _

lemma henkinExtra_mono_le (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    {j k : ℕ} (h : j ≤ k) :
    henkinExtra S₀ enum j ⊆ henkinExtra S₀ enum k := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (henkinExtra_mono S₀ enum _)

lemma henkin_consistent (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    (hS₀_con : Consistent S₀) (hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅) :
    ∀ k : ℕ, Consistent (S₀ ∪ (henkinExtra S₀ enum k : Set (Proposition ℒₛₑₜ))) := by
  intro k
  induction k with
  | zero =>
    simpa [henkinExtra] using hS₀_con
  | succ k ih =>
    unfold henkinExtra
    dsimp only
    split_ifs with hcon
    · cases hφ : enum k with
      | exs ψ =>
        rw [hφ] at hcon
        set E := henkinExtra S₀ enum k
        set c := max ψ.fvSup (E.sup Semiformula.fvSup)
        have hfreshS : ∀ χ ∈ S₀ ∪ (E : Set (Proposition ℒₛₑₜ)), c ∉ χ.freeVariables := by
          intro χ hχ hc
          rcases hχ with h1 | h2
          · rw [hS₀_closed χ h1] at hc; exact Finset.notMem_empty c hc
          · have hlt := fv_lt_fvSup χ hc
            have hle : χ.fvSup ≤ E.sup Semiformula.fvSup :=
              Finset.le_sup (f := Semiformula.fvSup) h2
            omega
        have hfreshψ : c ∉ ψ.freeVariables := by
          intro hc
          have hlt := fv_lt_fvSup ψ hc
          omega
        have hcon' := consistent_union_witness hcon hfreshS hfreshψ
        refine consistent_mono ?_ hcon'
        intro x hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h2
          rcases h2 with rfl | rfl | hE
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr hE)
      | _ =>
        refine consistent_mono ?_ hcon
        intro x hx
        rcases hx with h1 | h2
        · exact Or.inl (Or.inl h1)
        · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h2
          rcases h2 with rfl | hE
          · rw [← hφ]; exact Or.inr rfl
          · exact Or.inl (Or.inr hE)
    · exact ih

/- ## 6. Properties of the maximal consistent Henkin set `S` and Term/Quotient Model -/

lemma deriv_neg_elim {S : Set (Proposition ℒₛₑₜ)} (hcon : Consistent S)
    {φ : Proposition ℒₛₑₜ} (hmax : ∀ ψ, Consistent (S ∪ {ψ}) → ψ ∈ S) :
    φ ∈ S ↔ ∼φ ∉ S := by
  constructor
  · intro hφ hnφ
    exact hcon ⦃∼φ, φ⦄ (by
      intro x hx
      simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
      ⟨Derivation.contraction (deriv_em φ) (by
        intro x hx
        simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton,
          neg_map, Multiset.map_add, Multiset.map_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg_formula _).symm)⟩
  · intro hnφ
    by_contra hφ
    have h1 : ¬ Consistent (S ∪ {φ}) := fun hc => hφ (hmax φ hc)
    have h2 : ¬ Consistent (S ∪ {∼φ}) := fun hc => hnφ (hmax (∼φ) hc)
    unfold Consistent at h1 h2
    push Not at h1 h2
    obtain ⟨A₁, hA₁, ⟨d₁⟩⟩ := h1
    obtain ⟨A₂, hA₂, ⟨d₂⟩⟩ := h2
    let B₁ := A₁.filter (· ∈ S)
    let B₂ := A₂.filter (· ∈ S)
    have hsub₁ : ∼A₁ ⊆ ∼B₁ + ⦃∼φ⦄ := by
      intro x hx
      obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton]
      by_cases haS : a ∈ S
      · exact Or.inl (Multiset.mem_map.mpr ⟨a, Multiset.mem_filter.mpr ⟨haA, haS⟩, rfl⟩)
      · rcases hA₁ a haA with h | rfl
        · exact (haS h).elim
        · exact Or.inr rfl
    have hsub₂ : ∼A₂ ⊆ ∼B₂ + ⦃φ⦄ := by
      intro x hx
      obtain ⟨a, haA, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton]
      by_cases haS : a ∈ S
      · exact Or.inl (Multiset.mem_map.mpr ⟨a, Multiset.mem_filter.mpr ⟨haA, haS⟩, rfl⟩)
      · rcases hA₂ a haA with h | rfl
        · exact (haS h).elim
        · exact Or.inr (neg_neg_formula _)
    have dcut : Derivation (∼B₂ + ∼B₁) :=
      Derivation.cut (Derivation.contraction d₂ hsub₂) (Derivation.contraction d₁ hsub₁)
    refine hcon (B₂ + B₁) ?_ ⟨by simpa [neg_map] using dcut⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact (Multiset.mem_filter.mp h).2
    · exact (Multiset.mem_filter.mp h).2

lemma mem_of_deriv {S : Set (Proposition ℒₛₑₜ)} (hcon : Consistent S)
    (hmax : ∀ ψ, Consistent (S ∪ {ψ}) → ψ ∈ S)
    {A : Multiset (Proposition ℒₛₑₜ)} (hA : ∀ ψ ∈ A, ψ ∈ S)
    {φ : Proposition ℒₛₑₜ} (d : Derivation (∼A + ⦃φ⦄)) : φ ∈ S := by
  rw [deriv_neg_elim hcon hmax]
  intro hnφ
  refine hcon ((∼φ) ::ₘ A) ?_ ⟨?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hxA
    · exact hnφ
    · exact hA x hxA
  · refine Derivation.contraction d ?_
    intro x hx
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hx
    rw [neg_map, Multiset.map_cons, Multiset.mem_cons]
    rcases hx with h | rfl
    · exact Or.inr h
    · exact Or.inl (neg_neg_formula _).symm

theorem completeness_raw {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    ∃ (req rmem : ℕ → ℕ → Prop),
      (∀ ψ ∈ T, evalRaw req rmem Fin.elim0 id (Rewriting.emb ψ)) ∧
      ¬ evalRaw req rmem Fin.elim0 id (Rewriting.emb σ) := by
  let S₀ : Set (Proposition ℒₛₑₜ) :=
    {∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}
  have hS₀_con : Consistent S₀ := consistent_base hnp
  have hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅ := by
    intro φ hφ
    rcases hφ with rfl | ⟨ψ, _, rfl⟩
    · rw [freeVariables_neg]; exact freeVariables_emb σ
    · exact freeVariables_emb ψ
  obtain ⟨enum, henum⟩ := exists_enum_prop
  let Sk : ℕ → Set (Proposition ℒₛₑₜ) := fun k => S₀ ∪ (henkinExtra S₀ enum k : Set _)
  let S : Set (Proposition ℒₛₑₜ) := ⋃ k : ℕ, Sk k
  have hSk_con : ∀ k, Consistent (Sk k) := henkin_consistent S₀ enum hS₀_con hS₀_closed
  have hS_con : Consistent S := by
    intro A hA hd
    have hex : ∃ N : ℕ, ∀ φ ∈ A, φ ∈ Sk N := by
      clear hd
      induction A using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons a s ih =>
        obtain ⟨N₁, hN₁⟩ := ih (fun φ hφ => hA φ (Multiset.mem_cons_of_mem hφ))
        obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp (hA a (Multiset.mem_cons_self a s))
        refine ⟨max N₁ N₂, fun φ hφ => ?_⟩
        rcases Multiset.mem_cons.mp hφ with rfl | hs
        · rcases hN₂ with h0 | hE
          · exact Or.inl h0
          · exact Or.inr (henkinExtra_mono_le S₀ enum (le_max_right N₁ N₂) hE)
        · rcases hN₁ φ hs with h0 | hE
          · exact Or.inl h0
          · exact Or.inr (henkinExtra_mono_le S₀ enum (le_max_left N₁ N₂) hE)
    obtain ⟨N, hN⟩ := hex
    exact hSk_con N A hN hd
  have hS_max : ∀ φ : Proposition ℒₛₑₜ, Consistent (S ∪ {φ}) → φ ∈ S := by
    intro φ hcon
    obtain ⟨k, rfl⟩ := henum φ
    have hsub : Sk k ∪ {enum k} ⊆ S ∪ {enum k} := by
      intro x hx
      rcases hx with h | h
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k, h⟩)
      · exact Or.inr h
    have hconk : Consistent (Sk k ∪ {enum k}) := consistent_mono hsub hcon
    refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
    show enum k ∈ henkinExtra S₀ enum (k + 1)
    unfold henkinExtra
    dsimp only
    rw [if_pos hconk]
    cases enum k <;> simp
  have hS_witness : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ S → ∃ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ hmem
    obtain ⟨k, hk⟩ := henum (∃¹ ψ)
    have hconk : Consistent (Sk k ∪ {enum k}) := by
      rw [hk]
      refine consistent_mono ?_ hS_con
      intro x hx
      rcases hx with h | rfl
      · exact Set.mem_iUnion.mpr ⟨k, h⟩
      · exact hmem
    refine ⟨max ψ.fvSup ((henkinExtra S₀ enum k).sup Semiformula.fvSup),
      Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩⟩
    show ψ/[&_] ∈ henkinExtra S₀ enum (k + 1)
    rw [henkinExtra]
    dsimp only
    rw [if_pos hconk, hk]
    simp
  have hS_neg : ∀ φ, φ ∈ S ↔ ∼φ ∉ S := fun _ => deriv_neg_elim hS_con hS_max
  have hS_verum : (⊤ : Proposition ℒₛₑₜ) ∈ S :=
    mem_of_deriv hS_con hS_max (A := 0) (by simp) (by
      have h0 : ∼(0 : Multiset (Proposition ℒₛₑₜ)) + ⦃⊤⦄ = ⦃⊤⦄ := by simp [neg_map]
      rw [h0]; exact Derivation.verum)
  have hS_falsum : (⊥ : Proposition ℒₛₑₜ) ∉ S := by
    intro h
    exact (hS_neg ⊤).mp hS_verum h
  have hS_and : ∀ φ ψ : Proposition ℒₛₑₜ, (φ ⋏ ψ) ∈ S ↔ φ ∈ S ∧ ψ ∈ S := by
    intro φ ψ
    constructor
    · intro h
      have h1 : φ ∈ S := mem_of_deriv hS_con hS_max (A := ⦃φ ⋏ ψ⦄) (by simpa [atom_eq]) (by
        have d : Derivation (⦃φ⦄ + ⦃∼φ, ∼ψ⦄) :=
          Derivation.contraction (deriv_em φ) (by
            intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl)
        exact Derivation.contraction (Derivation.or d) (by
          intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
            Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_and φ ψ).symm))
      have h2 : ψ ∈ S := mem_of_deriv hS_con hS_max (A := ⦃φ ⋏ ψ⦄) (by simpa [atom_eq]) (by
        have d : Derivation (⦃ψ⦄ + ⦃∼φ, ∼ψ⦄) :=
          Derivation.contraction (deriv_em ψ) (by
            intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact Derivation.contraction (Derivation.or d) (by
          intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
            Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_and φ ψ).symm))
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact mem_of_deriv hS_con hS_max (A := ⦃φ, ψ⦄) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by
        have d1 : Derivation (∼⦃φ, ψ⦄ + ⦃φ⦄) :=
          Derivation.contraction (deriv_em φ) (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_add,
              Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl)
        have d2 : Derivation (∼⦃φ, ψ⦄ + ⦃ψ⦄) :=
          Derivation.contraction (deriv_em ψ) (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_add,
              Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl)
        exact Derivation.and d1 d2)
  have hS_or : ∀ φ ψ : Proposition ℒₛₑₜ, (φ ⋎ ψ) ∈ S ↔ φ ∈ S ∨ ψ ∈ S := by
    intro φ ψ
    rw [hS_neg (φ ⋎ ψ)]
    change (∼φ ⋏ ∼ψ) ∉ S ↔ _
    rw [hS_and, not_and_or, ← hS_neg φ, ← hS_neg ψ]
  have hS_exs : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ S ↔ ∃ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ
    constructor
    · exact hS_witness ψ
    · rintro ⟨c, hc⟩
      exact mem_of_deriv hS_con hS_max (A := ⦃ψ/[&c]⦄) (by simpa [atom_eq]) (by
        have d0 : Derivation (∼⦃ψ/[&c]⦄ + ⦃ψ/[&c]⦄) :=
          Derivation.contraction (deriv_em (ψ/[&c])) (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_singleton,
              Multiset.mem_singleton] at hx ⊢
            exact hx)
        exact Derivation.exs d0)
  have hS_all : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∀¹ ψ) ∈ S ↔ ∀ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ
    rw [hS_neg (∀¹ ψ)]
    change (∃¹ (∼ψ)) ∉ S ↔ _
    rw [hS_exs, not_exists]
    refine forall_congr' fun c => ?_
    have hneg : (∼ψ)/[&c] = ∼(ψ/[&c]) :=
      (Semiformula.rew (Rew.subst (![&c] : Fin 1 → Semiterm ℒₛₑₜ ℕ 0))).map_neg' ψ
    rw [hneg, ← hS_neg]
  let req : ℕ → ℕ → Prop := fun a b => (Semiformula.rel Language.Set.Rel.eq ![&a, &b]) ∈ S
  let rmem : ℕ → ℕ → Prop := fun a b => (Semiformula.rel Language.Set.Rel.mem ![&a, &b]) ∈ S
  have hvec_subst : ∀ {n : ℕ} (e : Fin n → ℕ) (v : Fin 2 → Semiterm ℒₛₑₜ ℕ n),
      (fun i : Fin 2 => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) =
        ![(&(tvRaw e id (v 0)) : Semiterm ℒₛₑₜ ℕ 0), (&(tvRaw e id (v 1)) : Semiterm ℒₛₑₜ ℕ 0)] := by
    intro n e v
    funext i; fin_cases i
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 0) = &(tvRaw e id (v 0))
      cases v 0 with | bvar _ => rfl | fvar _ => rfl | func f _ => exact (f : Empty).elim
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 1) = &(tvRaw e id (v 1))
      cases v 1 with | bvar _ => rfl | fvar _ => rfl | func f _ => exact (f : Empty).elim
  have htruth : ∀ (k : ℕ) {n : ℕ} (φ : Semiproposition ℒₛₑₜ n), complexity φ ≤ k →
      ∀ (e : Fin n → ℕ),
        evalRaw req rmem e id φ ↔ (Rew.subst (fun i => &(e i)) ▹ φ) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro n φ hk e
      cases φ with
      | verum => exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v =>
        cases r with
        | eq =>
          change req (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
        | mem =>
          change rmem (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
      | nrel r v =>
        cases r with
        | eq =>
          change ¬ req (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
        | mem =>
          change ¬ rmem (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
      | and _ _ => simp [complexity] at hk
      | or _ _ => simp [complexity] at hk
      | all _ => simp [complexity] at hk
      | exs _ => simp [complexity] at hk
    | succ k ih =>
      intro n φ hk e
      cases φ with
      | verum => exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v => exact ih (Semiformula.rel r v) (by simp [complexity]) e
      | nrel r v => exact ih (Semiformula.nrel r v) (by simp [complexity]) e
      | and φ₁ φ₂ =>
        simp only [complexity] at hk
        change (evalRaw req rmem e id φ₁ ∧ evalRaw req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋏ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_and, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | or φ₁ φ₂ =>
        simp only [complexity] at hk
        change (evalRaw req rmem e id φ₁ ∨ evalRaw req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋎ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_or, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | all φ =>
        simp only [complexity] at hk
        change (∀ d : ℕ, evalRaw req rmem (d :> e) id φ) ↔
          (∀¹ ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)) ∈ S
        rw [hS_all]
        refine forall_congr' fun d => (ih φ (by omega) (d :> e)).trans ?_
        have hcomp : Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)/[(&d : Semiterm ℒₛₑₜ ℕ 0)] := by
          change Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            Rew.subst (n' := 0) ![(&d : Semiterm ℒₛₑₜ ℕ 0)] ▹
              ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)
          rw [rew_comp]
          exact congrArg (· ▹ φ) (rew_ext (fun i => by cases i using Fin.cases <;> rfl) (fun _ => rfl))
        rw [hcomp]
      | exs φ =>
        simp only [complexity] at hk
        change (∃ d : ℕ, evalRaw req rmem (d :> e) id φ) ↔
          (∃¹ ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)) ∈ S
        rw [hS_exs]
        refine exists_congr fun d => (ih φ (by omega) (d :> e)).trans ?_
        have hcomp : Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)/[(&d : Semiterm ℒₛₑₜ ℕ 0)] := by
          change Rew.subst (n' := 0) (fun i => (&((d :> e) i) : Semiterm ℒₛₑₜ ℕ 0)) ▹ φ =
            Rew.subst (n' := 0) ![(&d : Semiterm ℒₛₑₜ ℕ 0)] ▹
              ((Rew.subst (n' := 0) (fun i => (&(e i) : Semiterm ℒₛₑₜ ℕ 0))).q ▹ φ)
          rw [rew_comp]
          exact congrArg (· ▹ φ) (rew_ext (fun i => by cases i using Fin.cases <;> rfl) (fun _ => rfl))
        rw [hcomp]
  have hsubst0 : ∀ φ : Proposition ℒₛₑₜ,
      Rew.subst (fun i : Fin 0 => &(Fin.elim0 i)) ▹ φ = φ := by
    intro φ
    have h1 : Rew.subst (L := ℒₛₑₜ) (ξ := ℕ) (fun i : Fin 0 => &(Fin.elim0 i)) = Rew.id :=
      rew_ext (fun i => Fin.elim0 i) (fun _ => rfl)
    rw [h1, rew_id_eq]
  refine ⟨req, rmem, ?_, ?_⟩
  · intro ψ hψ
    rw [htruth (complexity (Rewriting.emb ψ)) (Rewriting.emb ψ) le_rfl Fin.elim0, hsubst0]
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)⟩
  · rw [htruth (complexity (Rewriting.emb σ)) (Rewriting.emb σ) le_rfl Fin.elim0, hsubst0, hS_neg]
    push Not
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩

/- ## 7. Quotienting by `req` to obtain a normal model `(V, mem) ⊨ 𝗭𝗙𝗖` -/

lemma evalRaw_quotient {req rmem : ℕ → ℕ → Prop} (heqv : Equivalence req)
    (hresp : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → (rmem a₁ b₁ ↔ rmem a₂ b₂)) :
    let s : Setoid ℕ := ⟨req, heqv⟩
    let V := Quotient s
    let mem : V → V → Prop := Quotient.lift₂ rmem (fun a₁ b₁ a₂ b₂ h1 h2 => propext (hresp a₁ b₁ a₂ b₂ h1 h2))
    ∀ {ξ : Type*} {n : ℕ} (e : Fin n → ℕ) (ε : ξ → ℕ) (φ : Semiformula ℒₛₑₜ ξ n),
      evalM mem (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) φ ↔ evalRaw req rmem e ε φ := by
  intro s V mem ξ n e ε φ
  have htv : ∀ (m : ℕ) (e : Fin m → ℕ) (ε : ξ → ℕ) (t : Semiterm ℒₛₑₜ ξ m),
      tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) t = Quotient.mk s (tvRaw e ε t) := by
    intro m e ε t
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact (f : Empty).elim
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | eq =>
      change tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0) =
          tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1) ↔ _
      rw [htv, htv, Quotient.eq]; rfl
    | mem =>
      change mem (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0))
          (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv]; rfl
  | nrel r v =>
    cases r with
    | eq =>
      change ¬ (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0) =
          tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv, Quotient.eq]; rfl
    | mem =>
      change ¬ mem (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0))
          (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv]; rfl
  | and φ ψ ih1 ih2 => exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 e) (ih2 e)
  | all φ ih =>
    change (∀ d : V, evalM mem (d :> (Quotient.mk s ∘ e)) (Quotient.mk s ∘ ε) φ) ↔
      ∀ d : ℕ, evalRaw req rmem (d :> e) ε φ
    constructor
    · intro h d
      have hd := h (Quotient.mk s d)
      have hcons : (Quotient.mk s d :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (d :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons] at hd
      exact (ih (d :> e)).mp hd
    · intro h d
      refine Quotient.inductionOn d fun a => ?_
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons]
      exact (ih (a :> e)).mpr (h a)
  | exs φ ih =>
    change (∃ d : V, evalM mem (d :> (Quotient.mk s ∘ e)) (Quotient.mk s ∘ ε) φ) ↔
      ∃ d : ℕ, evalRaw req rmem (d :> e) ε φ
    constructor
    · rintro ⟨d, hd⟩
      refine Quotient.inductionOn d (fun a ha => ?_) hd
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons] at ha
      exact ⟨a, (ih (a :> e)).mp ha⟩
    · rintro ⟨a, ha⟩
      refine ⟨Quotient.mk s a, ?_⟩
      have hcons : (Quotient.mk s a :> (Quotient.mk s ∘ e)) = Quotient.mk s ∘ (a :> e) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hcons]
      exact (ih (a :> e)).mpr ha

theorem zfc_complete (σ : SetTheorySentence)
    (h : ∀ (V : Type) (mem : V → V → Prop),
      (∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ) →
      evalM mem Fin.elim0 Empty.elim σ) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 σ := by
  by_contra hnp
  obtain ⟨req, rmem, hT, hnσ⟩ := completeness_raw hnp
  have hemb : ∀ (ψ : SetTheorySentence),
      evalRaw req rmem Fin.elim0 Empty.elim ψ ↔
        evalRaw req rmem Fin.elim0 id (Rewriting.emb ψ) := by
    intro ψ
    symm
    refine (evalRaw_rew req rmem Fin.elim0 id Rew.emb ψ).trans ?_
    exact evalRaw_congr req rmem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)
  have hT0 : ∀ ψ ∈ 𝗭𝗙𝗖, evalRaw req rmem Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (hemb ψ).mpr (hT ψ hψ)
  have hrefl : ∀ a, req a a :=
    hT0 (Theory.Eq.refl ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
  have hsymm : ∀ {a b}, req a b → req b a := by
    have h1 := hT0 (Theory.Eq.symm ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    intro a b hab
    have h2 := h1 a b
    change ¬ req a b ∨ req b a at h2
    exact h2.resolve_left (not_not.mpr hab)
  have htrans : ∀ {a b c}, req a b → req b c → req a c := by
    have h1 := hT0 (Theory.Eq.trans ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.trans))
    intro a b c hab hbc
    have h2 := h1 a b c
    change ¬ req a b ∨ (¬ req b c ∨ req a c) at h2
    exact (h2.resolve_left (not_not.mpr hab)).resolve_left (not_not.mpr hbc)
  have heqv : Equivalence req := ⟨hrefl, hsymm, htrans⟩
  have hmem_fwd : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → rmem a₁ b₁ → rmem a₂ b₂ := by
    have hax : @Theory.Eq.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem ∈ 𝗭𝗙𝗖 :=
      Or.inl (ZermeloFraenkel.axiom_of_equality _ (@Theory.eqAxiom.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem))
    have h1 := hT0 _ hax
    intro a₁ b₁ a₂ b₂ h12 h34 hm
    have h2 := h1 b₂ a₂ b₁ a₁
    change ((¬ req a₁ a₂ ∨ (¬ req b₁ b₂ ∨ False)) ∨ (¬ rmem a₁ b₁ ∨ rmem a₂ b₂)) at h2
    rcases h2 with (h | h | h) | h | h
    · exact (h h12).elim
    · exact (h h34).elim
    · exact h.elim
    · exact (h hm).elim
    · exact h
  have hresp : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → (rmem a₁ b₁ ↔ rmem a₂ b₂) :=
    fun a₁ b₁ a₂ b₂ h1 h2 =>
      ⟨hmem_fwd a₁ b₁ a₂ b₂ h1 h2, hmem_fwd a₂ b₂ a₁ b₁ (hsymm h1) (hsymm h2)⟩
  let s : Setoid ℕ := ⟨req, heqv⟩
  let V := Quotient s
  let mem : V → V → Prop :=
    Quotient.lift₂ rmem (fun a₁ b₁ a₂ b₂ h1 h2 => propext (hresp a₁ b₁ a₂ b₂ h1 h2))
  have hV_zfc : ∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ := by
    intro ψ hψ
    have hq := (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim ψ).mpr (hT0 ψ hψ)
    exact (evalRaw_congr Eq mem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hq
  have hV_σ := h V mem hV_zfc
  have hraw_σ : evalRaw req rmem Fin.elim0 Empty.elim σ := by
    have hq : evalM mem (Quotient.mk s ∘ Fin.elim0) (Quotient.mk s ∘ Empty.elim) σ :=
      (evalRaw_congr Eq mem σ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hV_σ
    exact (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim σ).mp hq
  exact hnσ ((hemb σ).mp hraw_σ)

end C14Completeness

namespace C14Stage2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver C14Completeness
open scoped Classical

/- ## Section 1: `evalM` Connective Rules and `univCl` Elimination -/

lemma evalM_top {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    evalM mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := Iff.rfl

lemma evalM_bot {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    evalM mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := Iff.rfl

lemma evalM_eq {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t₁ t₂ : Semiterm ℒₛₑₜ ξ n) :
    evalM mem e ε (op(=).operator ![t₁, t₂]) ↔ tvRaw e ε t₁ = tvRaw e ε t₂ := Iff.rfl

lemma evalM_mem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t₁ t₂ : Semiterm ℒₛₑₜ ξ n) :
    evalM mem e ε (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔
      mem (tvRaw e ε t₁) (tvRaw e ε t₂) := Iff.rfl

lemma evalM_not {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (∼φ) ↔ ¬ evalM mem e ε φ :=
  evalRaw_neg Eq mem e ε φ

lemma evalM_and {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ ⋏ ψ) ↔ evalM mem e ε φ ∧ evalM mem e ε ψ := Iff.rfl

lemma evalM_or {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ ⋎ ψ) ↔ evalM mem e ε φ ∨ evalM mem e ε ψ := Iff.rfl

lemma evalM_imp {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ 🡒 ψ) ↔ (evalM mem e ε φ → evalM mem e ε ψ) := by
  change evalM mem e ε (∼φ) ∨ evalM mem e ε ψ ↔ _
  rw [evalM_not, imp_iff_not_or]

lemma evalM_iff {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ 🡘 ψ) ↔ (evalM mem e ε φ ↔ evalM mem e ε ψ) := by
  change evalM mem e ε (φ 🡒 ψ) ∧ evalM mem e ε (ψ 🡒 φ) ↔ _
  rw [evalM_imp, evalM_imp]
  exact iff_iff_implies_and_implies.symm

lemma evalM_all {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∀¹ φ) ↔ ∀ d : V, evalM mem (d :> e) ε φ := Iff.rfl

lemma evalM_exs {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∃¹ φ) ↔ ∃ d : V, evalM mem (d :> e) ε φ := Iff.rfl

lemma evalM_ballMem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (tvRaw e ε t) → evalM mem (d :> e) ε φ := by
  change (∀ d : V, evalM mem (d :> e) ε
    (Semiformula.Operator.Mem.mem.operator ![#0, Rew.bShift t] 🡒 φ)) ↔ _
  refine forall_congr' fun d => ?_
  rw [evalM_imp, evalM_mem]
  change (mem d (tvRaw (d :> e) ε (Rew.bShift t)) → _) ↔ _
  rw [tvRaw_bShift]

lemma evalM_bexsMem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (tvRaw e ε t) ∧ evalM mem (d :> e) ε φ := by
  change (∃ d : V, evalM mem (d :> e) ε
    (Semiformula.Operator.Mem.mem.operator ![#0, Rew.bShift t] ⋏ φ)) ↔ _
  refine exists_congr fun d => ?_
  rw [evalM_and, evalM_mem]
  change (mem d (tvRaw (d :> e) ε (Rew.bShift t)) ∧ _) ↔ _
  rw [tvRaw_bShift]

lemma evalM_subst {V : Type} {mem : V → V → Prop} {ξ : Type*} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    evalM mem e ε (φ ⇜ v) ↔ evalM mem (fun i => tvRaw e ε (v i)) ε φ := by
  exact evalRaw_rew Eq mem e ε (Rew.subst v) φ

lemma evalM_emb {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semisentence ℒₛₑₜ n) :
    evalM mem e ε (Rewriting.emb φ) ↔ evalM mem e Empty.elim φ := by
  refine (evalRaw_rew Eq mem e ε Rew.emb φ).trans ?_
  exact evalRaw_congr Eq mem φ rfl (funext fun x => x.elim)

lemma evalM_existsUnique {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∃¹! φ) ↔ ∃! y : V, evalM mem (y :> e) ε φ := by
  unfold Semiformula.existsUnique ExistsUnique
  rw [evalM_exs]
  refine exists_congr fun y => ?_
  rw [evalM_and, evalM_subst, evalM_all]
  have he1 : (fun k : Fin (n + 1) =>
      tvRaw (y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) k)) =
      (y :> e) := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    simp [BinderNotation.finSuccItr, tvRaw]
  rw [he1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [evalM_imp, evalM_subst, evalM_eq]
  have he2 : (fun k : Fin (n + 1) =>
      tvRaw (z :> y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) k)) =
      (z :> e) := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    simp [BinderNotation.finSuccItr, tvRaw]
  rw [he2]
  rfl

lemma tvRaw_toEmpty {V : Type} {n : ℕ} (e : Fin n → V) (ε : ℕ → V) (ε0 : Empty → V)
    (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅) :
    tvRaw e ε0 (t.toEmpty h) = tvRaw e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => exact absurd h (by simp [Semiterm.freeVariables])
  | func f _ => exact (f : Empty).elim

lemma evalM_toEmpty {V : Type} {mem : V → V → Prop} :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) (h : φ.freeVariables = ∅)
      (e : Fin n → V) (ε : ℕ → V) (ε0 : Empty → V),
      evalM mem e ε0 (φ.toEmpty h) ↔ evalM mem e ε φ
  | _, Semiformula.verum, _, _, _, _ => Iff.rfl
  | _, Semiformula.falsum, _, _, _, _ => Iff.rfl
  | _, Semiformula.rel Language.Set.Rel.eq v, h, e, ε, ε0 => by
      change tvRaw e ε0 ((v 0).toEmpty _) = tvRaw e ε0 ((v 1).toEmpty _) ↔
        tvRaw e ε (v 0) = tvRaw e ε (v 1)
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.rel Language.Set.Rel.mem v, h, e, ε, ε0 => by
      change mem (tvRaw e ε0 ((v 0).toEmpty _)) (tvRaw e ε0 ((v 1).toEmpty _)) ↔
        mem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.nrel Language.Set.Rel.eq v, h, e, ε, ε0 => by
      change ¬ tvRaw e ε0 ((v 0).toEmpty _) = tvRaw e ε0 ((v 1).toEmpty _) ↔
        ¬ tvRaw e ε (v 0) = tvRaw e ε (v 1)
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.nrel Language.Set.Rel.mem v, h, e, ε, ε0 => by
      change ¬ mem (tvRaw e ε0 ((v 0).toEmpty _)) (tvRaw e ε0 ((v 1).toEmpty _)) ↔
        ¬ mem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.and φ ψ, h, e, ε, ε0 =>
      and_congr (evalM_toEmpty φ _ e ε ε0) (evalM_toEmpty ψ _ e ε ε0)
  | _, Semiformula.or φ ψ, h, e, ε, ε0 =>
      or_congr (evalM_toEmpty φ _ e ε ε0) (evalM_toEmpty ψ _ e ε ε0)
  | _, Semiformula.all φ, h, e, ε, ε0 =>
      forall_congr' fun d => evalM_toEmpty φ h (d :> e) ε ε0
  | _, Semiformula.exs φ, h, e, ε, ε0 =>
      exists_congr fun d => evalM_toEmpty φ h (d :> e) ε ε0

lemma evalM_allClosure_elim {V : Type} {mem : V → V → Prop} :
    ∀ {m : ℕ} (ψ : Semiformula ℒₛₑₜ ℕ m) (ε : ℕ → V),
      evalM mem (Fin.elim0 : Fin 0 → V) ε (∀¹* ψ) →
        ∀ w : Fin m → V, evalM mem w ε ψ
  | 0, ψ, ε, h, w => by
      have hw : w = Fin.elim0 := Subsingleton.elim _ _
      rwa [hw]
  | m + 1, ψ, ε, h, w => by
      have h1 := evalM_allClosure_elim (m := m) (∀¹ ψ) ε h (fun i => w i.succ)
      have h2 := h1 (w 0)
      have hw : (w 0 :> fun i : Fin m => w i.succ) = w := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hw] at h2

lemma fixitr_fvar_aux (n m x : ℕ) :
    Rew.fixitr n m (Semiterm.fvar x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then Semiterm.bvar (Fin.natAdd n ⟨x, h⟩) else Semiterm.fvar (x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m (Semiterm.fvar x)) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl

lemma evalM_univCl_elim {V : Type} {mem : V → V → Prop} (ψ : Proposition ℒₛₑₜ)
    (h : evalM mem Fin.elim0 Empty.elim (Semiformula.univCl ψ)) (ε : ℕ → V) :
    evalM mem Fin.elim0 ε ψ := by
  let m := ψ.fvSup
  let εOuter : ℕ → V := fun k => ε (k + m)
  unfold Semiformula.univCl at h
  rw [evalM_toEmpty _ _ Fin.elim0 εOuter Empty.elim] at h
  unfold Semiformula.univCl' at h
  have h1 := evalM_allClosure_elim (Rew.fixitr 0 m ▹ ψ) εOuter h (fun i => ε i.val)
  have h2 := (evalRaw_rew Eq mem (fun i : Fin (0 + m) => ε i.val) εOuter (Rew.fixitr 0 m) ψ).mp h1
  refine (evalRaw_congr Eq mem ψ (Subsingleton.elim _ _) ?_).mp h2
  funext x
  rw [fixitr_fvar_aux 0 m x]
  by_cases hx : x < m
  · simp only [dif_pos hx, tvRaw, Fin.natAdd]
    simp
  · simp only [dif_neg hx, tvRaw, εOuter]
    congr 1
    omega

/- ## Section 2: Arbitrary Model of ZFC Toolkit -/

structure ZFCModel where
  V : Type
  mem : V → V → Prop
  sat : ∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ

section WithModel

variable (M0 : ZFCModel)

def mEv {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence n) : Prop :=
  evalM M0.mem e Empty.elim φ

lemma mEv_top {n : ℕ} (e : Fin n → M0.V) : mEv M0 e (⊤ : SetTheorySemisentence n) ↔ True := Iff.rfl
lemma mEv_bot {n : ℕ} (e : Fin n → M0.V) : mEv M0 e (⊥ : SetTheorySemisentence n) ↔ False := Iff.rfl
lemma mEv_eq {n : ℕ} (e : Fin n → M0.V) (t₁ t₂ : Semiterm ℒₛₑₜ Empty n) :
    mEv M0 e (op(=).operator ![t₁, t₂]) ↔ tvRaw e Empty.elim t₁ = tvRaw e Empty.elim t₂ := Iff.rfl
lemma mEv_mem {n : ℕ} (e : Fin n → M0.V) (t₁ t₂ : Semiterm ℒₛₑₜ Empty n) :
    mEv M0 e (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔
      M0.mem (tvRaw e Empty.elim t₁) (tvRaw e Empty.elim t₂) := Iff.rfl
lemma mEv_not {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence n) :
    mEv M0 e (∼φ) ↔ ¬ mEv M0 e φ := evalM_not e Empty.elim φ
lemma mEv_and {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ ⋏ ψ) ↔ mEv M0 e φ ∧ mEv M0 e ψ := Iff.rfl
lemma mEv_or {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ ⋎ ψ) ↔ mEv M0 e φ ∨ mEv M0 e ψ := Iff.rfl
lemma mEv_imp {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ 🡒 ψ) ↔ (mEv M0 e φ → mEv M0 e ψ) := evalM_imp e Empty.elim φ ψ
lemma mEv_iff {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ 🡘 ψ) ↔ (mEv M0 e φ ↔ mEv M0 e ψ) := evalM_iff e Empty.elim φ ψ
lemma mEv_all {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∀¹ φ) ↔ ∀ d : M0.V, mEv M0 (d :> e) φ := Iff.rfl
lemma mEv_exs {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∃¹ φ) ↔ ∃ d : M0.V, mEv M0 (d :> e) φ := Iff.rfl
lemma mEv_ballMem {n : ℕ} (e : Fin n → M0.V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (Semiformula.ballMem t φ) ↔
      ∀ d : M0.V, M0.mem d (tvRaw e Empty.elim t) → mEv M0 (d :> e) φ :=
  evalM_ballMem e Empty.elim t φ
lemma mEv_bexsMem {n : ℕ} (e : Fin n → M0.V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (Semiformula.bexsMem t φ) ↔
      ∃ d : M0.V, M0.mem d (tvRaw e Empty.elim t) ∧ mEv M0 (d :> e) φ :=
  evalM_bexsMem e Empty.elim t φ
lemma mEv_subst {n₁ n₂ : ℕ} (e : Fin n₂ → M0.V) (v : Fin n₁ → Semiterm ℒₛₑₜ Empty n₂)
    (φ : SetTheorySemisentence n₁) :
    mEv M0 e (φ ⇜ v) ↔ mEv M0 (fun i => tvRaw e Empty.elim (v i)) φ :=
  evalM_subst e Empty.elim v φ
lemma mEv_existsUnique {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∃¹! φ) ↔ ∃! y : M0.V, mEv M0 (y :> e) φ :=
  evalM_existsUnique e Empty.elim φ

lemma extV {x y : M0.V} (h : ∀ z : M0.V, M0.mem z x ↔ M0.mem z y) : x = y := by
  have hax : mEv M0 Fin.elim0 Axiom.extentionality :=
    M0.sat Axiom.extentionality (Or.inl ZermeloFraenkel.axiom_of_extentionality)
  unfold Axiom.extentionality at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_all] at h1
  have h2 := h1 y
  rw [mEv_iff, mEv_eq, mEv_all] at h2
  refine h2.mpr fun z => ?_
  rw [mEv_iff, mEv_mem, mEv_mem]
  exact h z

lemma exists_emptyV : ∃ e : M0.V, ∀ y : M0.V, ¬ M0.mem y e := by
  have hax : mEv M0 Fin.elim0 Axiom.empty :=
    M0.sat Axiom.empty (Or.inl ZermeloFraenkel.axiom_of_empty_set)
  unfold Axiom.empty at hax
  rw [mEv_exs] at hax
  obtain ⟨e, he⟩ := hax
  rw [mEv_all] at he
  refine ⟨e, fun y => ?_⟩
  have hy := he y
  rw [mEv_not, mEv_mem] at hy
  exact hy

noncomputable def emptyV : M0.V := (exists_emptyV M0).choose

lemma not_mem_emptyV (y : M0.V) : ¬ M0.mem y (emptyV M0) :=
  (exists_emptyV M0).choose_spec y

lemma exists_doubletonV (x y : M0.V) :
    ∃ p : M0.V, ∀ z : M0.V, M0.mem z p ↔ z = x ∨ z = y := by
  have hax : mEv M0 Fin.elim0 Axiom.pairing :=
    M0.sat Axiom.pairing (Or.inl ZermeloFraenkel.axiom_of_pairing)
  unfold Axiom.pairing at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_all] at h1
  have h2 := h1 y
  rw [mEv_exs] at h2
  obtain ⟨p, hp⟩ := h2
  rw [mEv_all] at hp
  refine ⟨p, fun z => ?_⟩
  have hz := hp z
  rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_eq] at hz
  exact hz

noncomputable def doubletonV (x y : M0.V) : M0.V := (exists_doubletonV M0 x y).choose

lemma mem_doubletonV {z x y : M0.V} :
    M0.mem z (doubletonV M0 x y) ↔ z = x ∨ z = y :=
  (exists_doubletonV M0 x y).choose_spec z

noncomputable def singletonV (x : M0.V) : M0.V := doubletonV M0 x x

lemma mem_singletonV {z x : M0.V} :
    M0.mem z (singletonV M0 x) ↔ z = x := by
  unfold singletonV
  rw [mem_doubletonV, or_self]

lemma exists_sUnionV (x : M0.V) :
    ∃ u : M0.V, ∀ z : M0.V, M0.mem z u ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w := by
  have hax : mEv M0 Fin.elim0 Axiom.union :=
    M0.sat Axiom.union (Or.inl ZermeloFraenkel.axiom_of_union)
  unfold Axiom.union at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_exs] at h1
  obtain ⟨u, hu⟩ := h1
  rw [mEv_all] at hu
  refine ⟨u, fun z => ?_⟩
  have hz := hu z
  rw [mEv_iff, mEv_mem, mEv_bexsMem] at hz
  exact hz

noncomputable def sUnionV (x : M0.V) : M0.V := (exists_sUnionV M0 x).choose

lemma mem_sUnionV {z x : M0.V} :
    M0.mem z (sUnionV M0 x) ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w :=
  (exists_sUnionV M0 x).choose_spec z

noncomputable def unionV (x y : M0.V) : M0.V := sUnionV M0 (doubletonV M0 x y)

lemma mem_unionV {z x y : M0.V} :
    M0.mem z (unionV M0 x y) ↔ M0.mem z x ∨ M0.mem z y := by
  unfold unionV
  rw [mem_sUnionV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (mem_doubletonV M0).mp hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨x, (mem_doubletonV M0).mpr (Or.inl rfl), hz⟩
    · exact ⟨y, (mem_doubletonV M0).mpr (Or.inr rfl), hz⟩

noncomputable def insertV (x y : M0.V) : M0.V := unionV M0 (singletonV M0 x) y

lemma mem_insertV {z x y : M0.V} :
    M0.mem z (insertV M0 x y) ↔ z = x ∨ M0.mem z y := by
  unfold insertV
  rw [mem_unionV, mem_singletonV]

lemma sUnionV_singletonV (x : M0.V) : sUnionV M0 (singletonV M0 x) = x := by
  apply extV M0
  intro z
  rw [mem_sUnionV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rwa [(mem_singletonV M0).mp hw] at hz
  · intro hz
    exact ⟨x, (mem_singletonV M0).mpr rfl, hz⟩

lemma exists_powersetV (x : M0.V) :
    ∃ P : M0.V, ∀ z : M0.V, M0.mem z P ↔ ∀ w : M0.V, M0.mem w z → M0.mem w x := by
  have hax : mEv M0 Fin.elim0 Axiom.power :=
    M0.sat Axiom.power (Or.inl ZermeloFraenkel.axiom_of_power_set)
  unfold Axiom.power at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_exs] at h1
  obtain ⟨P, hP⟩ := h1
  rw [mEv_all] at hP
  refine ⟨P, fun z => ?_⟩
  have hz := hP z
  rw [mEv_iff, mEv_mem, mEv_subst] at hz
  refine hz.trans ?_
  unfold SetTheory.isSubsetOf
  rw [mEv_ballMem]
  rfl

noncomputable def powersetV (x : M0.V) : M0.V := (exists_powersetV M0 x).choose

lemma mem_powersetV {z x : M0.V} :
    M0.mem z (powersetV M0 x) ↔ ∀ w : M0.V, M0.mem w z → M0.mem w x :=
  (exists_powersetV M0 x).choose_spec z

lemma foundationV (x : M0.V) (hne : ∃ y : M0.V, M0.mem y x) :
    ∃ y : M0.V, M0.mem y x ∧ ∀ z : M0.V, M0.mem z x → ¬ M0.mem z y := by
  have hax : mEv M0 Fin.elim0 Axiom.foundation :=
    M0.sat Axiom.foundation (Or.inl ZermeloFraenkel.axiom_of_foundation)
  unfold Axiom.foundation at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_imp, mEv_subst, mEv_bexsMem] at h1
  have hne' : mEv M0 ![x] SetTheory.isNonempty := hne
  have h2 := h1 (by
    unfold mEv at hne' ⊢
    refine (evalRaw_congr Eq M0.mem SetTheory.isNonempty ?_ rfl).mpr hne'
    funext i; fin_cases i; rfl)
  obtain ⟨y, hyx, hymin⟩ := h2
  rw [mEv_ballMem] at hymin
  refine ⟨y, hyx, fun z hzx => ?_⟩
  have hz := hymin z hzx
  rw [mEv_not, mEv_mem] at hz
  exact hz

lemma irreflV (x : M0.V) : ¬ M0.mem x x := by
  intro hxx
  obtain ⟨y, hy, hmin⟩ := foundationV M0 (singletonV M0 x) ⟨x, (mem_singletonV M0).mpr rfl⟩
  have hyx : y = x := (mem_singletonV M0).mp hy
  subst y
  exact hmin x ((mem_singletonV M0).mpr rfl) hxx

lemma asymmV {x y : M0.V} (hxy : M0.mem x y) (hyx : M0.mem y x) : False := by
  obtain ⟨u, hu, hmin⟩ := foundationV M0 (doubletonV M0 x y) ⟨x, (mem_doubletonV M0).mpr (Or.inl rfl)⟩
  rcases (mem_doubletonV M0).mp hu with rfl | rfl
  · exact hmin y ((mem_doubletonV M0).mpr (Or.inr rfl)) hyx
  · exact hmin x ((mem_doubletonV M0).mpr (Or.inl rfl)) hxy

lemma succV_inj {a b : M0.V} (h : insertV M0 a a = insertV M0 b b) : a = b := by
  by_contra hne
  have ha : M0.mem a (insertV M0 b b) := h ▸ (mem_insertV M0).mpr (Or.inl rfl)
  have hb : M0.mem b (insertV M0 a a) := h.symm ▸ (mem_insertV M0).mpr (Or.inl rfl)
  have hab : M0.mem a b := ((mem_insertV M0).mp ha).resolve_left hne
  have hba : M0.mem b a := ((mem_insertV M0).mp hb).resolve_left (Ne.symm hne)
  exact asymmV M0 hab hba

lemma sepV (X : M0.V) (φ : SetTheorySemiproposition 1) (ε : ℕ → M0.V) :
    ∃ Y : M0.V, ∀ z : M0.V, M0.mem z Y ↔ M0.mem z X ∧ evalM M0.mem ![z] ε φ := by
  have hax := M0.sat (Axiom.separationSchema φ) (Or.inl (ZermeloFraenkel.axiom_of_separation φ))
  have hinst := evalM_univCl_elim _ hax ε
  rw [evalM_all] at hinst
  have h1 := hinst X
  rw [evalM_exs] at h1
  obtain ⟨Y, hY⟩ := h1
  rw [evalM_all] at hY
  refine ⟨Y, fun z => ?_⟩
  have hz := hY z
  rw [evalM_iff, evalM_mem, evalM_and, evalM_mem, evalM_subst] at hz
  refine hz.trans (and_congr Iff.rfl ?_)
  refine evalRaw_congr Eq M0.mem φ ?_ rfl
  funext i; fin_cases i; rfl

lemma exists_sInterV (x : M0.V) :
    ∃ u : M0.V, ∀ z : M0.V, M0.mem z u ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y := by
  by_cases hne : ∃ w₀ : M0.V, M0.mem w₀ x
  · obtain ⟨w₀, hw₀⟩ := hne
    let φ : SetTheorySemiproposition 1 :=
      Semiformula.ballMem (&0) (Semiformula.rel Language.Set.Rel.mem ![#1, #0])
    obtain ⟨Y, hY⟩ := sepV M0 w₀ φ (fun _ => x)
    refine ⟨Y, fun z => ?_⟩
    rw [hY z]
    have hφ : evalM M0.mem ![z] (fun _ => x) φ ↔ ∀ y : M0.V, M0.mem y x → M0.mem z y := by
      dsimp only [φ]
      rw [evalM_ballMem]
      rfl
    rw [hφ]
    exact ⟨fun ⟨_, hall⟩ => ⟨⟨w₀, hw₀⟩, hall⟩, fun ⟨_, hall⟩ => ⟨hall w₀ hw₀, hall⟩⟩
  · refine ⟨emptyV M0, fun z => ?_⟩
    simp only [not_mem_emptyV, hne, false_and]

noncomputable def sInterV (x : M0.V) : M0.V := (exists_sInterV M0 x).choose

lemma mem_sInterV {z x : M0.V} :
    M0.mem z (sInterV M0 x) ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y :=
  (exists_sInterV M0 x).choose_spec z

noncomputable def kpairV (a b : M0.V) : M0.V :=
  doubletonV M0 (singletonV M0 a) (doubletonV M0 a b)

lemma kpairV_inj {a b c d : M0.V} (h : kpairV M0 a b = kpairV M0 c d) : a = c ∧ b = d := by
  have hc_mem : M0.mem (singletonV M0 c) (kpairV M0 a b) :=
    h ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
  have hac : a = c := by
    have ha_mem : M0.mem (singletonV M0 a) (kpairV M0 c d) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
    rcases (mem_doubletonV M0).mp ha_mem with h1 | h1
    · have : M0.mem c (singletonV M0 a) := h1 ▸ (mem_singletonV M0).mpr rfl
      exact ((mem_singletonV M0).mp this).symm
    · have : M0.mem c (singletonV M0 a) := h1 ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
      exact ((mem_singletonV M0).mp this).symm
  subst hac
  refine ⟨rfl, ?_⟩
  by_cases hab : a = b
  · subst hab
    have hd_mem : M0.mem (doubletonV M0 a d) (kpairV M0 a a) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    have hdaa : doubletonV M0 a d = singletonV M0 a := by
      rcases (mem_doubletonV M0).mp hd_mem with h1 | h1
      · exact h1
      · exact h1
    have : M0.mem d (singletonV M0 a) := hdaa ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    exact ((mem_singletonV M0).mp this).symm
  · have hne : doubletonV M0 a b ≠ singletonV M0 a := by
      intro heq
      have : M0.mem b (singletonV M0 a) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
      exact hab ((mem_singletonV M0).mp this).symm
    have hab_mem : M0.mem (doubletonV M0 a b) (kpairV M0 a d) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    have heq : doubletonV M0 a b = doubletonV M0 a d :=
      ((mem_doubletonV M0).mp hab_mem).resolve_left hne
    have : M0.mem b (doubletonV M0 a d) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    exact ((mem_doubletonV M0).mp this).resolve_left (Ne.symm hab)

lemma sInterV_kpairV (a b : M0.V) : sInterV M0 (kpairV M0 a b) = singletonV M0 a := by
  apply extV M0
  intro z
  rw [mem_sInterV, mem_singletonV]
  constructor
  · rintro ⟨_, hall⟩
    exact (mem_singletonV M0).mp (hall (singletonV M0 a) ((mem_doubletonV M0).mpr (Or.inl rfl)))
  · rintro rfl
    refine ⟨⟨singletonV M0 z, (mem_doubletonV M0).mpr (Or.inl rfl)⟩, fun y hy => ?_⟩
    rcases (mem_doubletonV M0).mp hy with rfl | rfl
    · exact (mem_singletonV M0).mpr rfl
    · exact (mem_doubletonV M0).mpr (Or.inl rfl)

lemma sUnionV_kpairV (a b : M0.V) : sUnionV M0 (kpairV M0 a b) = doubletonV M0 a b := by
  apply extV M0
  intro z
  rw [mem_sUnionV, mem_doubletonV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (mem_doubletonV M0).mp hw with rfl | rfl
    · exact Or.inl ((mem_singletonV M0).mp hz)
    · exact (mem_doubletonV M0).mp hz
  · rintro (rfl | rfl)
    · exact ⟨singletonV M0 z, (mem_doubletonV M0).mpr (Or.inl rfl), (mem_singletonV M0).mpr rfl⟩
    · exact ⟨doubletonV M0 a z, (mem_doubletonV M0).mpr (Or.inr rfl), (mem_doubletonV M0).mpr (Or.inr rfl)⟩

noncomputable def pi1V (w : M0.V) : M0.V := sUnionV M0 (sInterV M0 w)

lemma pi1V_kpairV (a b : M0.V) : pi1V M0 (kpairV M0 a b) = a := by
  unfold pi1V
  rw [sInterV_kpairV, sUnionV_singletonV]

lemma exists_pi2SepV (w : M0.V) :
    ∃ s : M0.V, ∀ z : M0.V, M0.mem z s ↔
      M0.mem z (sUnionV M0 w) ∧ (M0.mem z (sInterV M0 w) → sUnionV M0 w = sInterV M0 w) := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.mem ![#0, &0] 🡒
      Semiformula.rel Language.Set.Rel.eq ![&1, &0]
  let ε : ℕ → M0.V := fun k => if k = 0 then sInterV M0 w else sUnionV M0 w
  obtain ⟨s, hs⟩ := sepV M0 (sUnionV M0 w) φ ε
  refine ⟨s, fun z => ?_⟩
  rw [hs z]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_imp]
  rfl

noncomputable def pi2SepV (w : M0.V) : M0.V := (exists_pi2SepV M0 w).choose

lemma mem_pi2SepV {z w : M0.V} :
    M0.mem z (pi2SepV M0 w) ↔
      M0.mem z (sUnionV M0 w) ∧ (M0.mem z (sInterV M0 w) → sUnionV M0 w = sInterV M0 w) :=
  (exists_pi2SepV M0 w).choose_spec z

noncomputable def pi2V (w : M0.V) : M0.V := sUnionV M0 (pi2SepV M0 w)

lemma pi2V_kpairV (a b : M0.V) : pi2V M0 (kpairV M0 a b) = b := by
  unfold pi2V
  have hsep : pi2SepV M0 (kpairV M0 a b) = singletonV M0 b := by
    apply extV M0
    intro z
    rw [mem_pi2SepV, sUnionV_kpairV, sInterV_kpairV, mem_doubletonV, mem_singletonV, mem_singletonV]
    by_cases hab : a = b
    · subst hab
      have hdd : doubletonV M0 a a = singletonV M0 a := rfl
      simp [hdd]
    · have hne : doubletonV M0 a b ≠ singletonV M0 a := by
        intro heq
        have : M0.mem b (singletonV M0 a) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
        exact hab ((mem_singletonV M0).mp this).symm
      constructor
      · rintro ⟨rfl | rfl, h2⟩
        · exact (hne (h2 rfl)).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, fun hba => (hab hba.symm).elim⟩
  rw [hsep, sUnionV_singletonV]

/- ## Section 3: Basic `mEv` Evaluations & Remaining ZFC Set Constructors -/

lemma mEv_e0 (e1 e2 : Fin 0 → M0.V) (φ : SetTheorySemisentence 0) :
    mEv M0 e1 φ ↔ mEv M0 e2 φ := by
  rw [Subsingleton.elim e1 e2]

lemma mEv_e1 (y : M0.V) (e : Fin 0 → M0.V) (φ : SetTheorySemisentence 1) :
    mEv M0 (y :> e) φ ↔ mEv M0 ![y] φ := by
  rw [Subsingleton.elim e ![]]

lemma mEv_congr {n : ℕ} {e₁ e₂ : Fin n → M0.V} (φ : SetTheorySemisentence n) (he : e₁ = e₂) :
    mEv M0 e₁ φ ↔ mEv M0 e₂ φ := by
  subst he; rfl

lemma mEv_subst1 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 1) (i₀ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀]) ↔ mEv M0 ![e i₀] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k; rfl

lemma mEv_subst2 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 2) (i₀ i₁ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀, #i₁]) ↔ mEv M0 ![e i₀, e i₁] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k <;> rfl

lemma mEv_subst3 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 3) (i₀ i₁ i₂ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀, #i₁, #i₂]) ↔ mEv M0 ![e i₀, e i₁, e i₂] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k <;> rfl

lemma ev_isEmpty (x : M0.V) : mEv M0 ![x] SetTheory.isEmpty ↔ x = emptyV M0 := by
  unfold SetTheory.isEmpty
  rw [mEv_all]
  constructor
  · intro h
    apply extV M0
    intro z
    have hz := h z
    rw [mEv_not, mEv_mem] at hz
    exact ⟨fun hzx => (hz hzx).elim, fun hze => (not_mem_emptyV M0 z hze).elim⟩
  · rintro rfl y
    rw [mEv_not, mEv_mem]
    exact not_mem_emptyV M0 y

lemma ev_isNonempty (x : M0.V) : mEv M0 ![x] SetTheory.isNonempty ↔ ∃ y : M0.V, M0.mem y x := Iff.rfl

lemma ev_isSubsetOf (x y : M0.V) :
    mEv M0 ![x, y] SetTheory.isSubsetOf ↔ ∀ z : M0.V, M0.mem z x → M0.mem z y := by
  unfold SetTheory.isSubsetOf
  rw [mEv_ballMem]
  rfl

lemma ev_doubleton (p x y : M0.V) :
    mEv M0 ![p, x, y] SetTheory.doubleton.dfn ↔ p = doubletonV M0 x y := by
  unfold SetTheory.doubleton.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z p ↔ z = x ∨ z = y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_eq]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_doubletonV]
    · rintro rfl z
      rw [mem_doubletonV]

lemma ev_singleton (p x : M0.V) :
    mEv M0 ![p, x] SetTheory.singleton.dfn ↔ p = singletonV M0 x := by
  unfold SetTheory.singleton.dfn
  exact (mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 p x x)

lemma ev_sUnion (u x : M0.V) :
    mEv M0 ![u, x] SetTheory.sUnion.dfn ↔ u = sUnionV M0 x := by
  unfold SetTheory.sUnion.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z u ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_bexsMem]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_sUnionV]
    · rintro rfl z
      rw [mem_sUnionV]

lemma ev_union (u x y : M0.V) :
    mEv M0 ![u, x, y] SetTheory.union.dfn ↔ u = unionV M0 x y := by
  unfold SetTheory.union.dfn unionV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d : M0.V, d = doubletonV M0 x y → u = sUnionV M0 d).trans
    ⟨fun h => h (doubletonV M0 x y) rfl, fun h d hd => hd ▸ h⟩
  refine forall_congr' fun d => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 d x y))
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 u d))

lemma ev_insert (u x y : M0.V) :
    mEv M0 ![u, x, y] SetTheory.insert.dfn ↔ u = insertV M0 x y := by
  unfold SetTheory.insert.dfn insertV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ s : M0.V, s = singletonV M0 x → u = unionV M0 s y).trans
    ⟨fun h => h (singletonV M0 x) rfl, fun h s hs => hs ▸ h⟩
  refine forall_congr' fun s => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst2 M0 _ _ _ _).trans (ev_singleton M0 s x))
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_union M0 u s y))

lemma ev_sInter (u x : M0.V) :
    mEv M0 ![u, x] SetTheory.sInter.dfn ↔ u = sInterV M0 x := by
  unfold SetTheory.sInter.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V,
      M0.mem z u ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_and, mEv_ballMem]
    exact iff_congr Iff.rfl (and_congr ((mEv_subst1 M0 _ _ _).trans (ev_isNonempty M0 x)) Iff.rfl)
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_sInterV]
    · rintro rfl z
      rw [mem_sInterV]

lemma ev_kpair (k x y : M0.V) :
    mEv M0 ![k, x, y] SetTheory.kpair.dfn ↔ k = kpairV M0 x y := by
  unfold SetTheory.kpair.dfn kpairV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ x' : M0.V, x' = singletonV M0 x →
      ∀ z : M0.V, z = doubletonV M0 x y → k = doubletonV M0 x' z).trans
    ⟨fun h => h (singletonV M0 x) rfl (doubletonV M0 x y) rfl,
     fun h x' hx' z hz => by subst hx' hz; exact h⟩
  refine forall_congr' fun x' => ?_
  rw [mEv_imp, mEv_all]
  refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_singleton M0 x' x)) (forall_congr' fun z => ?_)
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 z x y))
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 k x' z))

lemma ev_pi1 (p w : M0.V) :
    mEv M0 ![p, w] SetTheory.kpair.π₁.dfn ↔ p = pi1V M0 w := by
  unfold SetTheory.kpair.π₁.dfn pi1V
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ i : M0.V, i = sInterV M0 w → p = sUnionV M0 i).trans
    ⟨fun h => h (sInterV M0 w) rfl, fun h i hi => hi ▸ h⟩
  refine forall_congr' fun i => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sInter M0 i w))
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 p i))

lemma ev_pi2 (p w : M0.V) :
    mEv M0 ![p, w] SetTheory.kpair.π₂.dfn ↔ p = pi2V M0 w := by
  unfold SetTheory.kpair.π₂.dfn pi2V
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ u : M0.V, u = sUnionV M0 w → ∀ i : M0.V, i = sInterV M0 w →
      ∀ s : M0.V, (∀ z : M0.V, M0.mem z s ↔ M0.mem z u ∧ (M0.mem z i → u = i)) →
        p = sUnionV M0 s).trans ?_
  · refine forall_congr' fun u => ?_
    rw [mEv_imp, mEv_all]
    refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 u w)) (forall_congr' fun i => ?_)
    rw [mEv_imp, mEv_all]
    refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_sInter M0 i w)) (forall_congr' fun s => ?_)
    rw [mEv_imp, mEv_all]
    refine imp_congr (forall_congr' fun z => ?_) ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 p s))
    rw [mEv_iff, mEv_mem, mEv_and, mEv_mem, mEv_imp, mEv_mem, mEv_eq]
    rfl
  · constructor
    · intro h
      exact h (sUnionV M0 w) rfl (sInterV M0 w) rfl (pi2SepV M0 w) (fun z => mem_pi2SepV M0)
    · intro hp u hu i hi s hs
      subst hu hi
      have hseq : s = pi2SepV M0 w := extV M0 fun z => (hs z).trans (mem_pi2SepV M0).symm
      rw [hseq, hp]

lemma ev_succ (y x : M0.V) :
    mEv M0 ![y, x] SetTheory.succ.dfn ↔ y = insertV M0 x x := by
  unfold SetTheory.succ.dfn SetTheory.isSucc
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z y ↔ z = x ∨ M0.mem z x).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_mem]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_insertV]
    · rintro rfl z
      rw [mem_insertV]

lemma ev_IsInductive (I : M0.V) :
    mEv M0 ![I] SetTheory.IsInductive.dfn ↔
      (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) := by
  unfold SetTheory.IsInductive.dfn
  rw [mEv_and, mEv_all, mEv_ballMem]
  refine and_congr ?_ ?_
  · refine (?_ : _ ↔ ∀ e : M0.V, e = emptyV M0 → M0.mem e I).trans
      ⟨fun h => h (emptyV M0) rfl, fun h e he => he.symm ▸ h⟩
    refine forall_congr' fun e => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_isEmpty M0 e)) Iff.rfl
  · refine forall₂_congr fun y _ => ?_
    rw [mEv_all]
    refine (?_ : _ ↔ ∀ y' : M0.V, y' = insertV M0 y y → M0.mem y' I).trans
      ⟨fun h => h (insertV M0 y y) rfl, fun h y' hy' => hy'.symm ▸ h⟩
    refine forall_congr' fun y' => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_succ M0 y' y)) Iff.rfl

/- Product, Von Neumann numerals, `vnOmegaV`, `relRangeV`, `funsV`, `zfcAppV` -/

lemma exists_prodV (X Y : M0.V) :
    ∃ P : M0.V, ∀ z : M0.V, M0.mem z P ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y := by
  let ambient := powersetV M0 (powersetV M0 (unionV M0 X Y))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&0)
      (Semiformula.bexsMem (&1)
        (Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))
  let ε : ℕ → M0.V := fun k => if k = 0 then X else Y
  obtain ⟨P, hP⟩ := sepV M0 ambient φ ε
  refine ⟨P, fun z => ?_⟩
  rw [hP z]
  have hφ : evalM M0.mem ![z] ε φ ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y := by
    dsimp only [φ]
    rw [evalM_bexsMem]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [evalM_bexsMem]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    change evalM M0.mem (y :> x :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 z x y)
    funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨x, hx, y, hy, rfl⟩
  rw [mem_powersetV]
  intro w hw
  rw [mem_powersetV]
  intro u hu
  rw [mem_unionV]
  rcases (mem_doubletonV M0).mp hw with rfl | rfl
  · rw [(mem_singletonV M0).mp hu]; exact Or.inl hx
  · rcases (mem_doubletonV M0).mp hu with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hy

noncomputable def prodV (X Y : M0.V) : M0.V := (exists_prodV M0 X Y).choose

lemma mem_prodV {z X Y : M0.V} :
    M0.mem z (prodV M0 X Y) ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y :=
  (exists_prodV M0 X Y).choose_spec z

lemma kpairV_mem_prodV {x y X Y : M0.V} :
    M0.mem (kpairV M0 x y) (prodV M0 X Y) ↔ M0.mem x X ∧ M0.mem y Y := by
  rw [mem_prodV]
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

lemma ev_prod (p X Y : M0.V) :
    mEv M0 ![p, X, Y] SetTheory.prod.dfn ↔ p = prodV M0 X Y := by
  unfold SetTheory.prod.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z p ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_bexsMem]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [mEv_bexsMem]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    exact (mEv_subst3 M0 _ _ _ _ _).trans (ev_kpair M0 z x y)
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_prodV]
    · rintro rfl z
      rw [mem_prodV]

noncomputable def vnNatV : ℕ → M0.V
  | 0 => emptyV M0
  | k + 1 => insertV M0 (vnNatV k) (vnNatV k)

lemma mem_vnNatV_iff {x : M0.V} {m : ℕ} :
    M0.mem x (vnNatV M0 m) ↔ ∃ k < m, x = vnNatV M0 k := by
  induction m with
  | zero =>
    simp [vnNatV, not_mem_emptyV]
  | succ m ih =>
    simp only [vnNatV, mem_insertV, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hlt, rfl⟩

lemma vnNatV_lt_mem {a b : ℕ} (h : a < b) : M0.mem (vnNatV M0 a) (vnNatV M0 b) :=
  (mem_vnNatV_iff M0).mpr ⟨a, h, rfl⟩

lemma vnNatV_inj : Function.Injective (vnNatV M0) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hm := vnNatV_lt_mem M0 hlt
    rw [← hab] at hm
    exact (irreflV M0 _ hm).elim
  · rfl
  · have hm := vnNatV_lt_mem M0 hgt
    rw [hab] at hm
    exact (irreflV M0 _ hm).elim

lemma exists_inductiveV :
    ∃ I : M0.V, M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I := by
  have hax : mEv M0 Fin.elim0 Axiom.infinity :=
    M0.sat Axiom.infinity (Or.inl ZermeloFraenkel.axiom_of_infinity)
  unfold Axiom.infinity at hax
  rw [mEv_exs] at hax
  obtain ⟨I, hI⟩ := hax
  refine ⟨I, (ev_IsInductive M0 I).mp ?_⟩
  exact (mEv_congr M0 SetTheory.IsInductive.dfn (by funext i; fin_cases i; rfl)).mp hI

lemma exists_vnOmegaV :
    ∃ ω : M0.V, ∀ x : M0.V, M0.mem x ω ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I := by
  obtain ⟨I₀, hI₀⟩ := exists_inductiveV M0
  let φ : SetTheorySemiproposition 1 :=
    Rewriting.emb “x. ∀ I, !SetTheory.IsInductive.dfn I → x ∈ I”
  obtain ⟨ω, hω⟩ := sepV M0 I₀ φ (fun _ => emptyV M0)
  refine ⟨ω, fun x => ?_⟩
  rw [hω x]
  have hφ : evalM M0.mem ![x] (fun _ => emptyV M0) φ ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I := by
    dsimp only [φ]
    rw [evalM_emb]
    change mEv M0 ![x] “x. ∀ I, !SetTheory.IsInductive.dfn I → x ∈ I” ↔ _
    rw [mEv_all]
    refine forall_congr' fun I => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_IsInductive M0 I)) Iff.rfl
  rw [hφ]
  exact ⟨And.right, fun hall => ⟨hall I₀ hI₀, hall⟩⟩

noncomputable def vnOmegaV : M0.V := (exists_vnOmegaV M0).choose

lemma mem_vnOmegaV_iff {x : M0.V} :
    M0.mem x (vnOmegaV M0) ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I :=
  (exists_vnOmegaV M0).choose_spec x

lemma vnNatV_mem_vnOmegaV (k : ℕ) : M0.mem (vnNatV M0 k) (vnOmegaV M0) := by
  rw [mem_vnOmegaV_iff]
  intro I ⟨h0, hs⟩
  induction k with
  | zero => exact h0
  | succ k ih => exact hs (vnNatV M0 k) ih

lemma exists_relRangeV (R : M0.V) :
    ∃ r : M0.V, ∀ y : M0.V, M0.mem y r ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R := by
  let ambient := sUnionV M0 (sUnionV M0 R)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (∃¹
        ((Rew.subst ![#0, #1, #2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          Semiformula.rel Language.Set.Rel.mem ![#0, &0]))
  obtain ⟨r, hr⟩ := sepV M0 ambient φ (fun _ => R)
  refine ⟨r, fun y => ?_⟩
  rw [hr y]
  have hφ : evalM M0.mem ![y] (fun _ => R) φ ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun x => ?_
    rw [evalM_exs]
    constructor
    · rintro ⟨p, hp1, hp2⟩
      change evalM M0.mem (p :> x :> y :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2]) at hp1
      rw [evalM_subst, evalM_emb] at hp1
      have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
        funext i; fin_cases i <;> rfl)
      subst hpeq
      exact hp2
    · intro hxy
      refine ⟨kpairV M0 x y, ?_, hxy⟩
      change evalM M0.mem (kpairV M0 x y :> x :> y :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
      funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun ⟨x, hx⟩ => ⟨?_, x, hx⟩⟩
  rw [mem_sUnionV]
  refine ⟨doubletonV M0 x y, ?_, (mem_doubletonV M0).mpr (Or.inr rfl)⟩
  rw [mem_sUnionV]
  exact ⟨kpairV M0 x y, hx, (mem_doubletonV M0).mpr (Or.inr rfl)⟩

noncomputable def relRangeV (R : M0.V) : M0.V := (exists_relRangeV M0 R).choose

lemma mem_relRangeV {y R : M0.V} :
    M0.mem y (relRangeV M0 R) ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R :=
  (exists_relRangeV M0 R).choose_spec y

lemma exists_funsV (X Y : M0.V) :
    ∃ F : M0.V, ∀ f : M0.V, M0.mem f F ↔
      (∀ p : M0.V, M0.mem p f → M0.mem p (prodV M0 X Y)) ∧
      ∀ x : M0.V, M0.mem x X → ∃! y : M0.V, M0.mem (kpairV M0 x y) f := by
  let ambient := powersetV M0 (prodV M0 X Y)
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (&0)
      (Semiformula.existsUnique
        (∃¹
          ((Rew.subst ![#0, #2, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
            Semiformula.rel Language.Set.Rel.mem ![#0, #3])))
  obtain ⟨F, hF⟩ := sepV M0 ambient φ (fun _ => X)
  refine ⟨F, fun f => ?_⟩
  rw [hF f, mem_powersetV]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_ballMem]
  refine forall₂_congr fun x _ => ?_
  rw [evalM_existsUnique]
  refine existsUnique_congr fun y => ?_
  rw [evalM_exs]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    change evalM M0.mem (p :> y :> x :> f :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1]) at hp1
    rw [evalM_subst, evalM_emb] at hp1
    have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
      funext i; fin_cases i <;> rfl)
    subst hpeq
    exact hp2
  · intro hxy
    refine ⟨kpairV M0 x y, ?_, hxy⟩
    change evalM M0.mem (kpairV M0 x y :> y :> x :> f :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1])
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
    funext i; fin_cases i <;> rfl

noncomputable def funsV (X Y : M0.V) : M0.V := (exists_funsV M0 X Y).choose

lemma mem_funsV {f X Y : M0.V} :
    M0.mem f (funsV M0 X Y) ↔
      (∀ p : M0.V, M0.mem p f → M0.mem p (prodV M0 X Y)) ∧
      ∀ x : M0.V, M0.mem x X → ∃! y : M0.V, M0.mem (kpairV M0 x y) f :=
  (exists_funsV M0 X Y).choose_spec f

lemma exists_zfcAppV (f x : M0.V) :
    ∃ v : M0.V, ∀ z : M0.V, M0.mem z v ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f := by
  let ambient := sUnionV M0 (relRangeV M0 f)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋏
        (∃¹ ((Rew.subst ![#0, &1, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
            Semiformula.rel Language.Set.Rel.mem ![#0, &0])))
  let ε : ℕ → M0.V := fun k => if k = 0 then f else x
  obtain ⟨v, hv⟩ := sepV M0 ambient φ ε
  refine ⟨v, fun z => ?_⟩
  rw [hv z]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_exs]
  refine exists_congr fun y => ?_
  rw [evalM_and]
  refine and_congr Iff.rfl ?_
  rw [evalM_exs]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    change evalM M0.mem (p :> y :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, #1]) at hp1
    rw [evalM_subst, evalM_emb] at hp1
    have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
      funext i; fin_cases i <;> rfl)
    subst hpeq
    exact hp2
  · intro hxy
    refine ⟨kpairV M0 x y, ?_, hxy⟩
    change evalM M0.mem (kpairV M0 x y :> y :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, #1])
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
    funext i; fin_cases i <;> rfl

noncomputable def zfcAppV (f x : M0.V) : M0.V := (exists_zfcAppV M0 f x).choose

lemma mem_zfcAppV {z f x : M0.V} :
    M0.mem z (zfcAppV M0 f x) ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f :=
  (exists_zfcAppV M0 f x).choose_spec z

lemma zfcAppV_of_unique {f x y : M0.V} (huniq : ∀ y' : M0.V, M0.mem (kpairV M0 x y') f ↔ y' = y) :
    zfcAppV M0 f x = y := by
  apply extV M0
  intro z
  rw [mem_zfcAppV]
  constructor
  · rintro ⟨_, y', hzy', hp⟩
    rw [(huniq y').mp hp] at hzy'
    exact hzy'
  · intro hzy
    have hmem : M0.mem (kpairV M0 x y) f := (huniq y).mpr rfl
    refine ⟨?_, y, hzy, hmem⟩
    rw [mem_sUnionV]
    exact ⟨y, (mem_relRangeV M0).mpr ⟨x, hmem⟩, hzy⟩

lemma zfcAppV_of_mem_funs {X Y f x y : M0.V}
    (hf : M0.mem f (funsV M0 X Y)) (hx : M0.mem x X) (hp : M0.mem (kpairV M0 x y) f) :
    zfcAppV M0 f x = y := by
  obtain ⟨_, huniq⟩ := (mem_funsV M0).mp hf
  obtain ⟨y0, hy0, hyeq⟩ := huniq x hx
  have hy : y = y0 := hyeq y hp
  subst hy
  exact zfcAppV_of_unique M0 fun y' => ⟨fun h => hyeq y' h, fun h => h ▸ hy0⟩

lemma zfcAppV_mem_codomain {X Y f x : M0.V}
    (hf : M0.mem f (funsV M0 X Y)) (hx : M0.mem x X) :
    M0.mem (zfcAppV M0 f x) Y := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hf
  obtain ⟨y, hy, _⟩ := huniq x hx
  rw [zfcAppV_of_mem_funs M0 hf hx hy]
  exact ((kpairV_mem_prodV M0).mp (hsub _ hy)).2

lemma funsV_ext {X Y f1 f2 : M0.V}
    (hf1 : M0.mem f1 (funsV M0 X Y)) (hf2 : M0.mem f2 (funsV M0 X Y))
    (heq : ∀ x : M0.V, M0.mem x X → zfcAppV M0 f1 x = zfcAppV M0 f2 x) : f1 = f2 := by
  obtain ⟨hsub1, huniq1⟩ := (mem_funsV M0).mp hf1
  obtain ⟨hsub2, huniq2⟩ := (mem_funsV M0).mp hf2
  apply extV M0
  intro p
  constructor
  · intro hp1
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodV M0).mp (hsub1 p hp1)
    have ha1 := zfcAppV_of_mem_funs M0 hf1 hx hp1
    obtain ⟨y2, hy2, _⟩ := huniq2 x hx
    have ha2 := zfcAppV_of_mem_funs M0 hf2 hx hy2
    have hy : y = y2 := by rw [← ha1, heq x hx, ha2]
    rwa [hy]
  · intro hp2
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodV M0).mp (hsub2 p hp2)
    have ha2 := zfcAppV_of_mem_funs M0 hf2 hx hp2
    obtain ⟨y1, hy1, _⟩ := huniq1 x hx
    have ha1 := zfcAppV_of_mem_funs M0 hf1 hx hy1
    have hy : y = y1 := by rw [← ha2, ← heq x hx, ha1]
    rwa [hy]

/- Encoded integers, finite lists, configurations, and tapes inside `M0` -/

noncomputable def intSetV : M0.V := prodV M0 (vnNatV M0 2) (vnOmegaV M0)

noncomputable def encodeIntV : ℤ → M0.V
  | Int.ofNat k => kpairV M0 (vnNatV M0 0) (vnNatV M0 k)
  | Int.negSucc k => kpairV M0 (vnNatV M0 1) (vnNatV M0 k)

lemma encodeIntV_mem (z : ℤ) : M0.mem (encodeIntV M0 z) (intSetV M0) := by
  unfold intSetV
  cases z with
  | ofNat k =>
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), vnNatV_mem_vnOmegaV M0 k⟩
  | negSucc k =>
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), vnNatV_mem_vnOmegaV M0 k⟩

lemma encodeIntV_inj : Function.Injective (encodeIntV M0) := by
  intro z1 z2 heq
  cases z1 <;> cases z2 <;> dsimp only [encodeIntV] at heq
  · rw [vnNatV_inj M0 (kpairV_inj M0 heq).2]
  · exact absurd (vnNatV_inj M0 (kpairV_inj M0 heq).1) (by decide)
  · exact absurd (vnNatV_inj M0 (kpairV_inj M0 heq).1) (by decide)
  · rw [vnNatV_inj M0 (kpairV_inj M0 heq).2]

noncomputable def listToV : List M0.V → M0.V
  | [] => emptyV M0
  | x :: xs => insertV M0 x (listToV xs)

lemma mem_listToV {z : M0.V} {xs : List M0.V} :
    M0.mem z (listToV M0 xs) ↔ z ∈ xs := by
  induction xs with
  | nil => simp [listToV, not_mem_emptyV]
  | cons x xs ih => simp [listToV, mem_insertV, ih]

noncomputable def cfgSetV (N : ℕ) : M0.V :=
  prodV M0 (vnNatV M0 N) (prodV M0 (intSetV M0) (funsV M0 (intSetV M0) (vnNatV M0 2)))

lemma exists_emptyTapeV :
    ∃ g : M0.V, ∀ p : M0.V, M0.mem p g ↔ ∃ u : M0.V, M0.mem u (intSetV M0) ∧ p = kpairV M0 u (vnNatV M0 0) := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Rew.subst ![#1, #0, &0] ▹ Rewriting.emb SetTheory.kpair.dfn)
  obtain ⟨g, hg⟩ := sepV M0 ambient φ (fun _ => vnNatV M0 0)
  refine ⟨g, fun p => ?_⟩
  rw [hg p]
  have hφ : evalM M0.mem ![p] (fun _ => vnNatV M0 0) φ ↔ ∃ u : M0.V, p = kpairV M0 u (vnNatV M0 0) := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun u => ?_
    change evalM M0.mem (u :> p :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, #0, &0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u (vnNatV M0 0))
    funext i; fin_cases i <;> rfl
  rw [hφ]
  constructor
  · rintro ⟨hp, u, rfl⟩
    exact ⟨u, ((kpairV_mem_prodV M0).mp hp).1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(kpairV_mem_prodV M0).mpr ⟨hu, vnNatV_lt_mem M0 (by decide : 0 < 2)⟩, u, rfl⟩

noncomputable def emptyTapeV : M0.V := (exists_emptyTapeV M0).choose

lemma mem_emptyTapeV {p : M0.V} :
    M0.mem p (emptyTapeV M0) ↔ ∃ u : M0.V, M0.mem u (intSetV M0) ∧ p = kpairV M0 u (vnNatV M0 0) :=
  (exists_emptyTapeV M0).choose_spec p

lemma emptyTapeV_mem_funs : M0.mem (emptyTapeV M0) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := (mem_emptyTapeV M0).mp hp
    exact (kpairV_mem_prodV M0).mpr ⟨hu, vnNatV_lt_mem M0 (by decide : 0 < 2)⟩
  · intro u hu
    refine ⟨vnNatV M0 0, (mem_emptyTapeV M0).mpr ⟨u, hu, rfl⟩, fun y hy => ?_⟩
    obtain ⟨u', _, heq⟩ := (mem_emptyTapeV M0).mp hy
    exact (kpairV_inj M0 heq).2

lemma emptyTapeV_app {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (emptyTapeV M0) u = vnNatV M0 0 :=
  zfcAppV_of_mem_funs M0 (emptyTapeV_mem_funs M0) hu ((mem_emptyTapeV M0).mpr ⟨u, hu, rfl⟩)

lemma exists_updateTapeV (g pos val : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0, &1, &2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        (∀¹ (∼(Rew.subst ![#1, &1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))))
  let ε : ℕ → M0.V := fun k => if k = 0 then g else if k = 1 then pos else val
  obtain ⟨g', hg'⟩ := sepV M0 ambient φ ε
  refine ⟨g', fun p => ?_⟩
  rw [hg' p]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_or, evalM_and, evalM_all]
  refine or_congr ?_ (and_congr Iff.rfl (forall_congr' fun v => ?_))
  · change evalM M0.mem ![p] ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, &2]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos val)
    funext i; fin_cases i <;> rfl
  · rw [evalM_not]
    refine not_congr ?_
    change evalM M0.mem (v :> p :> ![]) ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, &1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos v)
    funext i; fin_cases i <;> rfl

noncomputable def updateTapeV (g pos val : M0.V) : M0.V := (exists_updateTapeV M0 g pos val).choose

lemma mem_updateTapeV {p g pos val : M0.V} :
    M0.mem p (updateTapeV M0 g pos val) ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) :=
  (exists_updateTapeV M0 g pos val).choose_spec p

lemma updateTapeV_mem_funs {g pos val : M0.V}
    (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hpos : M0.mem pos (intSetV M0)) (hval : M0.mem val (vnNatV M0 2)) :
    M0.mem (updateTapeV M0 g pos val) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_updateTapeV M0).mp hp).1, fun u hu => ?_⟩
  by_cases hup : u = pos
  · subst hup
    refine ⟨val, (mem_updateTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩, ?_⟩
    intro y hy
    rcases ((mem_updateTapeV M0).mp hy).2 with heq | ⟨_, hne⟩
    · exact (kpairV_inj M0 heq).2
    · exact (hne y rfl).elim
  · obtain ⟨y0, hy0, hyeq⟩ := huniq u hu
    refine ⟨y0, ?_, ?_⟩
    · exact (mem_updateTapeV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩
    · intro y hy
      rcases ((mem_updateTapeV M0).mp hy).2 with heq | ⟨hyg, _⟩
      · exact (hup (kpairV_inj M0 heq).1).elim
      · exact hyeq y hyg

lemma updateTapeV_app {g pos val u : M0.V}
    (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hpos : M0.mem pos (intSetV M0)) (hval : M0.mem val (vnNatV M0 2))
    (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (updateTapeV M0 g pos val) u =
      if u = pos then val else zfcAppV M0 g u := by
  have hf := updateTapeV_mem_funs M0 hg hpos hval
  by_cases hup : u = pos
  · subst hup
    rw [if_pos rfl]
    exact zfcAppV_of_mem_funs M0 hf hpos
      ((mem_updateTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩)
  · rw [if_neg hup]
    obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
    obtain ⟨y0, hy0, _⟩ := huniq u hu
    have happ_g : zfcAppV M0 g u = y0 := zfcAppV_of_mem_funs M0 hg hu hy0
    rw [happ_g]
    exact zfcAppV_of_mem_funs M0 hf hu
      ((mem_updateTapeV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩)

/- ## Section 4: `EvalTermAt` Combinators and `Constant14` Evaluations in `M0` -/

def EvalTermAt {m : ℕ} (e : Fin m → M0.V) (Ψ : SetTheorySemisentence (m + 1)) (val : M0.V) : Prop :=
  ∀ y : M0.V, mEv M0 (y :> e) Ψ ↔ y = val

def DefinesConst (Ψ : SetTheorySemisentence 1) (c : M0.V) : Prop :=
  ∀ y : M0.V, mEv M0 ![y] Ψ ↔ y = c

lemma et_bvar_succ {m : ℕ} (e : Fin m → M0.V) (i : Fin m) :
    EvalTermAt M0 e (op(=).operator (#0 :> #(i.succ) :> ![])) (e i) := by
  intro y
  change y = (y :> e) i.succ ↔ y = e i
  rfl

lemma et_bvar1 {m : ℕ} (a : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> e) (op(=).operator (#0 :> #1 :> ![])) a :=
  et_bvar_succ M0 (a :> e) 0

lemma et_bvar2 {m : ℕ} (a b : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> e) (op(=).operator (#0 :> #2 :> ![])) b :=
  et_bvar_succ M0 (a :> b :> e) 1

lemma et_bvar3 {m : ℕ} (a b c : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> e) (op(=).operator (#0 :> #3 :> ![])) c :=
  et_bvar_succ M0 (a :> b :> c :> e) 2

lemma et_bvar4 {m : ℕ} (a b c d : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> e) (op(=).operator (#0 :> #4 :> ![])) d :=
  et_bvar_succ M0 (a :> b :> c :> d :> e) 3

lemma et_bvar5 {m : ℕ} (a b c d f : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> f :> e) (op(=).operator (#0 :> #5 :> ![])) f :=
  et_bvar_succ M0 (a :> b :> c :> d :> f :> e) 4

lemma et_bvar6 {m : ℕ} (a b c d f g : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> f :> g :> e) (op(=).operator (#0 :> #6 :> ![])) g :=
  et_bvar_succ M0 (a :> b :> c :> d :> f :> g :> e) 5

lemma ev_nestFunc0_raw {m : ℕ} (φ : SetTheorySemisentence 1) (y : M0.V) (e : Fin m → M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![]) ↔ mEv M0 ![y] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_imp, mEv_top, mEv_subst]
  simp only [true_imp_iff]
  refine mEv_congr M0 φ ?_
  funext i; fin_cases i; rfl

lemma et_const0 {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : M0.V}
    (hΨ : DefinesConst M0 Ψ c) (e : Fin m → M0.V) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc Ψ ![]) c := by
  intro y
  rw [ev_nestFunc0_raw]
  exact hΨ y

lemma ev_nestFunc1_raw {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (y : M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀]) ↔ mEv M0 ![y, v₀] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₀ : M0.V, d₀ = v₀ → mEv M0 ![y, d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [mEv_imp, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin 1).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · rfl
  have he1 : (fun k : Fin 2 =>
      tvRaw (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 1) :> fun i : Fin 1 => #(i.addCast m.succ)) k)) =
      ![y, d₀] := by
    funext k; fin_cases k <;> rfl
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

lemma et_comp1 {m : ℕ} {φ : SetTheorySemisentence 2} {G : M0.V → M0.V}
    (hφ : ∀ y x₀ : M0.V, mEv M0 ![y, x₀] φ ↔ y = G x₀)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc φ ![Ψ₀]) (G v₀) := by
  intro y
  rw [ev_nestFunc1_raw M0 φ h₀ y, hφ y v₀]

lemma ev_nestFunc2_raw {m : ℕ} (φ : SetTheorySemisentence 3)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) (y : M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) ↔ mEv M0 ![y, v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₁ d₀ : M0.V, (d₀ = v₀ ∧ d₁ = v₁) → mEv M0 ![y, d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [mEv_all]
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [mEv_imp, mEv_and, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst, mEv_subst]
  have he_psi0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases rfl (fun j => rfl) k
  have he_psi1 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((1 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => rfl) k
    simp [h1, tvRaw]
  have he_phi : (fun k : Fin 3 =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 2) :> fun i : Fin 2 => #(i.addCast m.succ)) k)) =
      ![y, d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · rfl
    · rfl
    · change tvRaw (d₀ :> d₁ :> y :> e) Empty.elim (#((1 : Fin 2).addCast m.succ)) = d₁
      simp [h1, tvRaw]
  rw [he_psi0, he_psi1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

lemma et_comp2 {m : ℕ} {φ : SetTheorySemisentence 3} {G : M0.V → M0.V → M0.V}
    (hφ : ∀ y x₀ x₁ : M0.V, mEv M0 ![y, x₀, x₁] φ ↔ y = G x₀ x₁)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) (G v₀ v₁) := by
  intro y
  rw [ev_nestFunc2_raw M0 φ h₀ h₁ y, hφ y v₀ v₁]

lemma ev_nest1 {m : ℕ} (φ : SetTheorySemisentence 1)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) :
    mEv M0 e (Semiformula.nestFormulae φ ![Ψ₀]) ↔ mEv M0 ![v₀] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₀ : M0.V, d₀ = v₀ → mEv M0 ![d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [mEv_imp, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> e) Empty.elim
        ((#((0 : Fin 1).addCast m) :> fun j : Fin m => #(j.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases rfl (fun j => rfl) k
  have he1 : (fun k : Fin 1 =>
      tvRaw (d₀ :> e) Empty.elim (#(k.addCast m))) = ![d₀] := by
    funext k; fin_cases k; rfl
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

lemma ev_nest2 {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) :
    mEv M0 e (Semiformula.nestFormulae φ ![Ψ₀, Ψ₁]) ↔ mEv M0 ![v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₁ d₀ : M0.V, (d₀ = v₀ ∧ d₁ = v₁) → mEv M0 ![d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [mEv_all]
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [mEv_imp, mEv_and, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim
        ((#((0 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k; refine Fin.cases rfl (fun j => rfl) k
  have he1 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim
        ((#((1 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => rfl) k
    simp [h1, tvRaw]
  have he_phi : (fun k : Fin 2 =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim (#(k.addCast m))) = ![d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · rfl
    · change tvRaw (d₀ :> d₁ :> e) Empty.elim (#((1 : Fin 2).addCast m)) = d₁
      simp [h1, tvRaw]
  rw [he0, he1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

lemma ev_faf_eq {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ = v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    exact (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
  · intro heq d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    exact heq

lemma ev_faf_ne {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ ≠ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    have hv2 := (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rwa [mEv_not, mEv_eq] at hv2
  · intro hne d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [mEv_not, mEv_eq]
    exact hne

lemma ev_faf_mem {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      M0.mem v₁ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    exact (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
  · intro hmem d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    exact hmem

lemma ev_faf_notMem {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      ¬ M0.mem v₁ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    have hv2 := (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rwa [mEv_not, mEv_mem] at hv2
  · intro hnm d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [mEv_not, mEv_mem]
    exact hnm

lemma ev_faf_ball {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : M0.V}
    (h₁ : EvalTermAt M0 e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    mEv M0 e (∀¹ (T₁ 🡒 Semiformula.ballMem (#0) φ)) ↔
      ∀ x : M0.V, M0.mem x v₁ → mEv M0 (x :> v₁ :> e) φ := by
  rw [mEv_all]
  constructor
  · intro h x hx
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_ballMem] at hv1
    exact hv1 x hx
  · intro h d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_ballMem]
    exact h

lemma ev_faf_bexs {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : M0.V}
    (h₁ : EvalTermAt M0 e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    mEv M0 e (∀¹ (T₁ 🡒 Semiformula.bexsMem (#0) φ)) ↔
      ∃ x : M0.V, M0.mem x v₁ ∧ mEv M0 (x :> v₁ :> e) φ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_bexsMem] at hv1
    exact hv1
  · intro h d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_bexsMem]
    exact h

lemma dc_isω : DefinesConst M0 SetTheory.isω (vnOmegaV M0) := by
  intro w
  unfold SetTheory.isω
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ x : M0.V, M0.mem x w ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I).trans ?_
  · refine forall_congr' fun x => ?_
    rw [mEv_iff, mEv_mem, mEv_all]
    refine iff_congr Iff.rfl (forall_congr' fun I => ?_)
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_IsInductive M0 I)) Iff.rfl
  · constructor
    · intro h
      apply extV M0
      intro x
      rw [h x, mem_vnOmegaV_iff]
    · rintro rfl x
      rw [mem_vnOmegaV_iff]

lemma ev_range (r R : M0.V) :
    mEv M0 ![r, R] SetTheory.range.dfn ↔ r = relRangeV M0 R := by
  unfold SetTheory.range.dfn
  change mEv M0 ![r, R] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ y : M0.V, M0.mem y r ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R).trans ?_
  · refine forall_congr' fun y => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 y _) (et_bvar3 M0 _ y r _)) ?_
    rw [mEv_exs]
    refine exists_congr fun x => ?_
    exact ev_faf_mem M0
      (et_comp2 M0 (ev_kpair M0) (et_bvar1 M0 x _) (et_bvar2 M0 x y _))
      (et_bvar5 M0 _ x y r R _)
  · constructor
    · intro h
      apply extV M0
      intro y
      rw [h y, mem_relRangeV]
    · rintro rfl y
      rw [mem_relRangeV]

lemma ev_function (F Y X : M0.V) :
    mEv M0 ![F, Y, X] SetTheory.function.dfn ↔ F = funsV M0 X Y := by
  unfold SetTheory.function.dfn
  change mEv M0 ![F, Y, X] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ f : M0.V, M0.mem f F ↔ M0.mem f (funsV M0 X Y)).trans ?_
  · refine forall_congr' fun f => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 f _) (et_bvar3 M0 _ f F _)) ?_
    rw [mEv_and, mem_funsV]
    refine and_congr ?_ ?_
    · rw [ev_nest2 M0 SetTheory.isSubsetOf (et_bvar1 M0 f _)
        (et_comp2 M0 (ev_prod M0) (et_bvar4 M0 f F Y X _) (et_bvar3 M0 f F Y _)), ev_isSubsetOf]
    · rw [ev_faf_ball M0 (et_bvar4 M0 f F Y X _)]
      refine forall₂_congr fun x _ => ?_
      rw [mEv_existsUnique]
      refine existsUnique_congr fun y => ?_
      exact ev_faf_mem M0
        (et_comp2 M0 (ev_kpair M0) (et_bvar2 M0 y x _) (et_bvar1 M0 y _))
        (et_bvar5 M0 _ y x _ f _)
  · constructor
    · intro h; exact extV M0 h
    · rintro rfl f; rfl

lemma ev_value (v f x : M0.V) :
    mEv M0 ![v, f, x] SetTheory.value.dfn ↔ v = zfcAppV M0 f x := by
  unfold SetTheory.value.dfn
  change mEv M0 ![v, f, x] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z v ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 z _) (et_bvar3 M0 _ z v _)) ?_
    rw [mEv_and]
    refine and_congr ?_ ?_
    · exact ev_faf_mem M0 (et_bvar1 M0 z _)
        (et_comp1 M0 (ev_sUnion M0) (et_comp1 M0 (ev_range M0) (et_bvar4 M0 _ z v f _)))
    · rw [mEv_exs]
      refine exists_congr fun y => ?_
      rw [mEv_and]
      refine and_congr
        (ev_faf_mem M0 (et_bvar2 M0 y z _) (et_bvar2 M0 _ y _))
        (ev_faf_mem M0 (et_comp2 M0 (ev_kpair M0) (et_bvar5 M0 y z v f x _) (et_bvar1 M0 y _))
          (et_bvar5 M0 _ y z v f _))
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_zfcAppV]
    · rintro rfl z
      rw [mem_zfcAppV]

/- `Constant14` evaluations -/

lemma dc_zero : DefinesConst M0 Constant14.zero (emptyV M0) := by
  intro z
  unfold Constant14.zero
  exact (mEv_subst1 M0 _ _ _).trans (ev_isEmpty M0 z)

lemma dc_numeral (k : ℕ) : DefinesConst M0 (Constant14.numeral k) (vnNatV M0 k) := by
  induction k with
  | zero => exact dc_zero M0
  | succ k ih =>
    intro y
    unfold Constant14.numeral vnNatV
    exact et_comp1 M0 (ev_succ M0) ih y

lemma dc_setPair {Ψ₁ Ψ₂ : SetTheorySemisentence 1} {v₁ v₂ : M0.V}
    (h₁ : DefinesConst M0 Ψ₁ v₁) (h₂ : DefinesConst M0 Ψ₂ v₂) :
    DefinesConst M0 (Constant14.setPair Ψ₁ Ψ₂) (kpairV M0 v₁ v₂) := by
  intro y
  unfold Constant14.setPair
  have h := et_comp2 M0 (ev_kpair M0) (h₁ ·) (h₂ ·) y
  rwa [mEv_e1] at h

lemma dc_setTriple {Ψ₁ Ψ₂ Ψ₃ : SetTheorySemisentence 1} {v₁ v₂ v₃ : M0.V}
    (h₁ : DefinesConst M0 Ψ₁ v₁) (h₂ : DefinesConst M0 Ψ₂ v₂) (h₃ : DefinesConst M0 Ψ₃ v₃) :
    DefinesConst M0 (Constant14.setTriple Ψ₁ Ψ₂ Ψ₃) (kpairV M0 v₁ (kpairV M0 v₂ v₃)) :=
  dc_setPair M0 h₁ (dc_setPair M0 h₂ h₃)

lemma dc_finiteSet_map {α : Type*} (l : List α)
    (fForm : α → SetTheorySemisentence 1) (fVal : α → M0.V)
    (hf : ∀ a, DefinesConst M0 (fForm a) (fVal a)) :
    DefinesConst M0 (Constant14.finiteSet (l.map fForm)) (listToV M0 (l.map fVal)) := by
  induction l with
  | nil => exact dc_zero M0
  | cons a as ih =>
    intro y
    simp only [List.map_cons, Constant14.finiteSet, listToV]
    have h := et_comp2 M0 (ev_insert M0) (hf a ·) (ih ·) y
    rwa [mEv_e1] at h

lemma dc_integers : DefinesConst M0 Constant14.integers (intSetV M0) := by
  intro y
  unfold Constant14.integers intSetV
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_isω M0) _))

lemma dc_integerZero : DefinesConst M0 Constant14.integerZero (encodeIntV M0 0) := by
  intro y
  unfold Constant14.integerZero
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _) (et_const0 M0 (dc_numeral M0 0) _))

lemma ev_integerSucc_of_mem {w : M0.V} (hw : M0.mem w (intSetV M0)) (w' : M0.V) :
    mEv M0 ![w', w] Constant14.integerSucc.dfn ↔
      ((pi1V M0 w = vnNatV M0 0 ∧
          w' = kpairV M0 (vnNatV M0 0) (insertV M0 (pi2V M0 w) (pi2V M0 w))) ∨
        (pi1V M0 w = vnNatV M0 1 ∧
          ((pi2V M0 w = vnNatV M0 0 ∧ w' = encodeIntV M0 0) ∨
            ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ pi2V M0 w = insertV M0 m m ∧
              w' = kpairV M0 (vnNatV M0 1) m))) := by
  unfold Constant14.integerSucc.dfn
  rw [mEv_or, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w' w _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_notMem M0 (et_bvar2 M0 w' w _) (et_const0 M0 (dc_integers M0) _)]
  simp only [hw, not_true_eq_false, false_and, or_false, true_and]
  rw [mEv_or, mEv_and, mEv_and, mEv_or, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 0) _))
      (ev_faf_eq M0 (et_bvar1 M0 w' _)
        (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
          (et_comp1 M0 (ev_succ M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ w' w _))))))
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 1) _))
      (or_congr
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 0) _))
          (ev_faf_eq M0 (et_bvar1 M0 w' _) (et_const0 M0 (dc_integerZero M0) _)))
        ?_))
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_isω M0) _)]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 m (vnOmegaV M0) w' w _))
      (et_comp1 M0 (ev_succ M0) (et_bvar2 M0 _ m _)))
    (ev_faf_eq M0 (et_bvar3 M0 m (vnOmegaV M0) w' _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 1) _) (et_bvar2 M0 _ m _)))

lemma ev_integerSucc_encode (z : ℤ) (w' : M0.V) :
    mEv M0 ![w', encodeIntV M0 z] Constant14.integerSucc.dfn ↔ w' = encodeIntV M0 (z + 1) := by
  rw [ev_integerSucc_of_mem M0 (encodeIntV_mem M0 z)]
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  have h10 : vnNatV M0 1 ≠ vnNatV M0 0 := h01.symm
  cases z with
  | ofNat k =>
    simp only [encodeIntV, pi1V_kpairV, pi2V_kpairV, h01, false_and, or_false, true_and]
    rfl
  | negSucc k =>
    simp only [encodeIntV, pi1V_kpairV, pi2V_kpairV, h10, false_and, false_or, true_and]
    cases k with
    | zero =>
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          vnNatV M0 0 = insertV M0 m m ∧ w' = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        have : M0.mem m (vnNatV M0 0) := hm ▸ (mem_insertV M0).mpr (Or.inl rfl)
        exact not_mem_emptyV M0 m this
      simp only [true_and, hno, or_false]
      rfl
    | succ k =>
      have hne0 : vnNatV M0 (k + 1) ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by omega)
      simp only [hne0, false_and, false_or]
      constructor
      · rintro ⟨m, _, hsucc, rfl⟩
        have hm : vnNatV M0 k = m := succV_inj M0 hsucc
        subst hm
        rfl
      · rintro rfl
        exact ⟨vnNatV M0 k, vnNatV_mem_vnOmegaV M0 k, rfl, rfl⟩

lemma ev_integerPred_encode (z : ℤ) (w' : M0.V) :
    mEv M0 ![w', encodeIntV M0 z] Constant14.integerPred.dfn ↔ w' = encodeIntV M0 (z - 1) := by
  unfold Constant14.integerPred.dfn
  rw [mEv_or, mEv_and, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w' (encodeIntV M0 z) _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_mem M0 (et_bvar1 M0 w' _) (et_const0 M0 (dc_integers M0) _),
      ev_nest2 M0 Constant14.integerSucc.dfn (et_bvar2 M0 w' (encodeIntV M0 z) _) (et_bvar1 M0 w' _),
      ev_faf_notMem M0 (et_bvar2 M0 w' (encodeIntV M0 z) _) (et_const0 M0 (dc_integers M0) _)]
  simp only [encodeIntV_mem M0 z, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw', hsucc⟩
    rw [ev_integerSucc_of_mem M0 hw'] at hsucc
    obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hw'
    rw [pi1V_kpairV, pi2V_kpairV] at hsucc
    have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
    rcases hsucc with ⟨rfl, hzeq⟩ | ⟨rfl, ⟨rfl, hzeq⟩ | ⟨m, _, hr_eq, hzeq⟩⟩
    · cases z with
      | ofNat k =>
        have hk := (kpairV_inj M0 hzeq).2
        cases k with
        | zero =>
          have : M0.mem r (vnNatV M0 0) := hk ▸ (mem_insertV M0).mpr (Or.inl rfl)
          exact (not_mem_emptyV M0 r this).elim
        | succ k' =>
          have hrk : vnNatV M0 k' = r := succV_inj M0 hk
          subst r
          change encodeIntV M0 (Int.ofNat k') = _
          exact congrArg (encodeIntV M0) (by simp only [Int.ofNat_eq_natCast]; omega)
      | negSucc k =>
        exact (h01.symm (kpairV_inj M0 hzeq).1).elim
    · have hz0 : z = 0 := encodeIntV_inj M0 hzeq
      subst hz0
      rfl
    · cases z with
      | ofNat k =>
        exact (h01 (kpairV_inj M0 hzeq).1).elim
      | negSucc k =>
        have hmk : vnNatV M0 k = m := (kpairV_inj M0 hzeq).2
        subst m
        rw [hr_eq]
        change encodeIntV M0 (Int.negSucc (k + 1)) = _
        exact congrArg (encodeIntV M0) (by omega)
  · rintro rfl
    refine ⟨encodeIntV_mem M0 (z - 1), ?_⟩
    rw [ev_integerSucc_encode M0 (z - 1) (encodeIntV M0 z)]
    congr 1
    omega

lemma dc_configSet (N : ℕ) : DefinesConst M0 (Constant14.configSet N) (cfgSetV M0 N) := by
  intro y
  unfold Constant14.configSet cfgSetV
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_numeral M0 N) _)
      (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_integers M0) _)
        (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _))))

def entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) : SetTheorySemisentence 1 :=
  Constant14.transitionEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

noncomputable def entryVal (t : ℕ × ℕ × ℕ × ℕ × ℕ) : M0.V :=
  kpairV M0 (kpairV M0 (vnNatV M0 t.1) (vnNatV M0 t.2.1))
    (kpairV M0 (vnNatV M0 t.2.2.1) (kpairV M0 (vnNatV M0 t.2.2.2.1) (vnNatV M0 t.2.2.2.2)))

lemma dc_entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    DefinesConst M0 (entryForm t) (entryVal M0 t) := by
  unfold entryForm Constant14.transitionEntry entryVal
  exact dc_setPair M0 (dc_setPair M0 (dc_numeral M0 _) (dc_numeral M0 _))
    (dc_setTriple M0 (dc_numeral M0 _) (dc_numeral M0 _) (dc_numeral M0 _))

def transTuples {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let o := Constant14.transitionCode M q sym
      (q.val, sym.val, o.1, o.2.1, o.2.2)).flatten ++
  List.ofFn fun sym : Fin 2 =>
    (n, sym.val, n, sym.val, Constant14.directionCode none)

noncomputable def instrTableV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : M0.V :=
  listToV M0 ((transTuples M).map (entryVal M0))

lemma dc_instructionTable {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 (Constant14.instructionTable M) (instrTableV M0 M) := by
  unfold Constant14.instructionTable instrTableV
  have hmap : (transTuples M).map entryForm = Constant14.transitionEntries M := by
    simp [transTuples, Constant14.transitionEntries, entryForm, List.map_flatten,
      List.map_ofFn, Function.comp_def]
  rw [← hmap]
  exact dc_finiteSet_map M0 (transTuples M) entryForm (entryVal M0) (dc_entryForm M0)

def transLookup {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (qCode symCode : ℕ) :
    ℕ × ℕ × ℕ :=
  if hq : qCode < n then
    if hs : symCode < 2 then
      Constant14.transitionCode M ⟨qCode, hq⟩ ⟨symCode, hs⟩
    else (n, 0, 1)
  else (n, symCode, 1)

lemma transitionCode_bounds {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (q : Fin n) (sym : Fin 2) :
    let o := Constant14.transitionCode M q sym
    o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
  dsimp only [Constant14.transitionCode]
  cases M q sym with
  | none =>
    dsimp only [Constant14.directionCode]
    exact ⟨Nat.lt_succ_self n, sym.isLt, by decide⟩
  | some p =>
    rcases p with ⟨q', ⟨sym', d⟩⟩
    dsimp only
    refine ⟨?_, sym'.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some qv => exact Nat.lt_succ_of_lt qv.isLt
    · cases d <;> decide

lemma instrTableV_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode symCode : ℕ) (hq : qCode < n + 1) (hs : symCode < 2) :
    zfcAppV M0 (instrTableV M0 M) (kpairV M0 (vnNatV M0 qCode) (vnNatV M0 symCode)) =
      let o := transLookup M qCode symCode
      kpairV M0 (vnNatV M0 o.1) (kpairV M0 (vnNatV M0 o.2.1) (vnNatV M0 o.2.2)) := by
  have hmem_iff : ∀ p : M0.V, M0.mem p (instrTableV M0 M) ↔
      (∃ (q : Fin n) (sym : Fin 2),
        let o := Constant14.transitionCode M q sym
        p = entryVal M0 (q.val, sym.val, o.1, o.2.1, o.2.2)) ∨
      (∃ sym : Fin 2, p = entryVal M0 (n, sym.val, n, sym.val, 1)) := by
    intro p
    unfold instrTableV
    rw [mem_listToV, List.mem_map]
    simp only [transTuples, List.mem_append, List.mem_flatten, List.mem_ofFn, Constant14.directionCode]
    constructor
    · rintro ⟨t, (⟨l, ⟨q, rfl⟩, ht⟩ | ⟨sym, rfl⟩), rfl⟩
      · obtain ⟨sym, rfl⟩ := List.mem_ofFn.mp ht
        exact Or.inl ⟨q, sym, rfl⟩
      · exact Or.inr ⟨sym, rfl⟩
    · rintro (⟨q, sym, rfl⟩ | ⟨sym, rfl⟩)
      · exact ⟨_, Or.inl ⟨_, ⟨q, rfl⟩, List.mem_ofFn.mpr ⟨sym, rfl⟩⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨sym, rfl⟩, rfl⟩
  let o := transLookup M qCode symCode
  apply zfcAppV_of_unique M0
  intro y
  rw [hmem_iff]
  constructor
  · rintro (⟨q, sym, heq⟩ | ⟨sym, heq⟩)
    · obtain ⟨h1, rfl⟩ := kpairV_inj M0 heq
      obtain ⟨hq1, hs1⟩ := kpairV_inj M0 h1
      have hqc : qCode = q.val := vnNatV_inj M0 hq1
      have hsc : symCode = sym.val := vnNatV_inj M0 hs1
      subst hqc hsc
      dsimp only [o, transLookup]
      rw [dif_pos q.isLt, dif_pos sym.isLt]
    · obtain ⟨h1, rfl⟩ := kpairV_inj M0 heq
      obtain ⟨hq1, hs1⟩ := kpairV_inj M0 h1
      have hqc : qCode = n := vnNatV_inj M0 hq1
      have hsc : symCode = sym.val := vnNatV_inj M0 hs1
      subst qCode symCode
      dsimp only [o, transLookup]
      rw [dif_neg (Nat.lt_irrefl n)]
  · rintro rfl
    by_cases hqn : qCode < n
    · left
      refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]
      rw [dif_pos hqn, dif_pos hs]; rfl
    · have hqe : qCode = n := by omega
      subst qCode
      right
      refine ⟨⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]
      rw [dif_neg (Nat.lt_irrefl n)]; rfl

lemma dc_emptyTape : DefinesConst M0 Constant14.emptyTape (emptyTapeV M0) := by
  intro f
  unfold Constant14.emptyTape
  rw [mEv_and]
  rw [ev_faf_mem M0 (et_bvar1 M0 f _)
        (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _)),
      ev_faf_ball M0 (et_const0 M0 (dc_integers M0) _)]
  refine (and_congr Iff.rfl (forall₂_congr fun i _ =>
      (?_ : _ ↔ zfcAppV M0 f i = vnNatV M0 0))).trans ?_
  · exact ev_faf_eq M0
      (et_comp2 M0 (ev_value M0) (et_bvar3 M0 i (intSetV M0) f _) (et_bvar1 M0 i _))
      (et_const0 M0 (dc_numeral M0 0) _)
  · constructor
    · rintro ⟨hf, hall⟩
      refine funsV_ext M0 hf (emptyTapeV_mem_funs M0) fun u hu => ?_
      rw [hall u hu, emptyTapeV_app M0 hu]
    · rintro rfl
      exact ⟨emptyTapeV_mem_funs M0, fun u hu => emptyTapeV_app M0 hu⟩

/- ## Section 5: `nextStepV`, Halting Trace Simulation, and `model_satisfies_halts` -/

lemma exists_nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ∃ F : M0.V, ∀ e : M0.V, M0.mem e F ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) := by
  let ambient := prodV M0 (cfgSetV M0 (n + 1)) (cfgSetV M0 (n + 1))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&0)
      (Semiformula.bexsMem (&0)
        ((Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          (Rew.subst ![#0, #1] ▹
            Rewriting.emb (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)))))
  obtain ⟨F, hF⟩ := sepV M0 ambient φ (fun _ => cfgSetV M0 (n + 1))
  refine ⟨F, fun e => ?_⟩
  rw [hF e]
  have hφ : evalM M0.mem ![e] (fun _ => cfgSetV M0 (n + 1)) φ ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) := by
    dsimp only [φ]
    rw [evalM_bexsMem]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    rw [evalM_bexsMem]
    refine exists_congr fun z' => and_congr Iff.rfl ?_
    rw [evalM_and]
    refine and_congr ?_ ?_
    · change evalM M0.mem (z' :> z :> e :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 e z z')
      funext i; fin_cases i <;> rfl
    · change evalM M0.mem (z' :> z :> e :> ![]) _
        ((Rewriting.emb (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))) ⇜ ![#0, #1]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine evalRaw_congr Eq M0.mem _ ?_ rfl
      funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨z, hz, z', hz', rfl, _⟩
  exact (kpairV_mem_prodV M0).mpr ⟨hz, hz'⟩

noncomputable def nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : M0.V :=
  (exists_nextStepV M0 M).choose

lemma mem_nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) {e : M0.V} :
    M0.mem e (nextStepV M0 M) ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) :=
  (exists_nextStepV M0 M).choose_spec e

lemma dc_nextStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) (nextStepV M0 M) := by
  intro p
  unfold Constant14.nextStep
  change mEv M0 ![p] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ e : M0.V, M0.mem e p ↔ M0.mem e (nextStepV M0 M)).trans
    ⟨fun h => extV M0 h, fun h e => by rw [h]⟩
  refine forall_congr' fun e => ?_
  rw [mEv_iff, mem_nextStepV]
  refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 e _) (et_bvar3 M0 _ e p _)) ?_
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  refine exists_congr fun z' => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_bvar5 M0 z' _ z _ e _)
      (et_comp2 M0 (ev_kpair M0) (et_bvar4 M0 _ z' _ z _) (et_bvar2 M0 _ z' _)))
    (ev_nest2 M0 (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))
      (et_bvar1 M0 z' _) (et_bvar3 M0 z' _ z _))

abbrev ExtCfg (n : ℕ) := Option (Fin n) × ℤ × Tape (Fin 2)

def extInit (n : ℕ) [NeZero n] : ExtCfg n := (some 0, 0, Tape.mk₁ [])

def extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ExtCfg n → ExtCfg n
  | (none, pos, T) => (none, pos, T)
  | (some q, pos, T) =>
    match M q T.head with
    | none => (none, pos, T)
    | some (q', Stmt.write sym d) =>
      let pos' := match d with
        | Dir.left => pos - 1
        | Dir.right => pos + 1
      (q', pos', (T.write sym).move d)

lemma blank_tape_nth (i : ℤ) : (Tape.mk₁ ([] : List (Fin 2))).nth i = 0 := by
  cases i with
  | ofNat k =>
    cases k <;> simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]
  | negSucc k =>
    simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]

noncomputable def simStepTape {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (c : ExtCfg n) (g : M0.V) : M0.V :=
  match c with
  | (none, _, _) => g
  | (some q, pos, T) =>
    match M q T.head with
    | none => g
    | some (_, Stmt.write sym _) =>
      updateTapeV M0 g (encodeIntV M0 pos) (vnNatV M0 sym.val)

noncomputable def simTape {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ℕ → M0.V
  | 0 => emptyTapeV M0
  | k + 1 => simStepTape M0 M ((extStep M)^[k] (extInit n)) (simTape M k)

lemma simTape_spec {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    let c := (extStep M)^[k] (extInit n)
    M0.mem (simTape M0 M k) (funsV M0 (intSetV M0) (vnNatV M0 2)) ∧
      ∀ m : ℤ, zfcAppV M0 (simTape M0 M k) (encodeIntV M0 m) =
        vnNatV M0 (c.2.2.nth (m - c.2.1)).val := by
  induction k with
  | zero =>
    refine ⟨emptyTapeV_mem_funs M0, fun m => ?_⟩
    rw [simTape, emptyTapeV_app M0 (encodeIntV_mem M0 m)]
    change vnNatV M0 0 = vnNatV M0 ((Tape.mk₁ ([] : List (Fin 2))).nth (m - 0)).val
    rw [blank_tape_nth]
    rfl
  | succ k ih =>
    rcases hext : (extStep M)^[k] (extInit n) with ⟨qOpt, pos, T⟩
    rw [hext] at ih
    dsimp only at ih
    obtain ⟨hg, happ⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply', hext, simTape, hext]
    cases qOpt with
    | none =>
      exact ⟨hg, happ⟩
    | some q =>
      dsimp only [extStep, simStepTape]
      cases hMq : M q T.head with
      | none =>
        exact ⟨hg, happ⟩
      | some out =>
        rcases out with ⟨q', ⟨sym, d⟩⟩
        dsimp only
        have hg' : M0.mem (updateTapeV M0 (simTape M0 M k) (encodeIntV M0 pos) (vnNatV M0 sym.val))
            (funsV M0 (intSetV M0) (vnNatV M0 2)) :=
          updateTapeV_mem_funs M0 hg (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt)
        refine ⟨hg', fun m => ?_⟩
        rw [updateTapeV_app M0 hg (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt) (encodeIntV_mem M0 m)]
        cases d with
        | left =>
          dsimp only
          rw [Tape.move_left_nth]
          have hidx : m - (pos - 1) - 1 = m - pos := by omega
          rw [hidx, Tape.write_nth]
          by_cases hmp : m = pos
          · subst hmp
            rw [if_pos rfl, sub_self, if_pos rfl]
          · have hne1 : encodeIntV M0 m ≠ encodeIntV M0 pos := fun h => hmp (encodeIntV_inj M0 h)
            have hne2 : m - pos ≠ 0 := by omega
            rw [if_neg hne1, if_neg hne2, happ m]
        | right =>
          dsimp only
          rw [Tape.move_right_nth]
          have hidx : m - (pos + 1) + 1 = m - pos := by omega
          rw [hidx, Tape.write_nth]
          by_cases hmp : m = pos
          · subst hmp
            rw [if_pos rfl, sub_self, if_pos rfl]
          · have hne1 : encodeIntV M0 m ≠ encodeIntV M0 pos := fun h => hmp (encodeIntV_inj M0 h)
            have hne2 : m - pos ≠ 0 := by omega
            rw [if_neg hne1, if_neg hne2, happ m]

noncomputable def simCfgV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) : M0.V :=
  let c := (extStep M)^[k] (extInit n)
  kpairV M0 (vnNatV M0 (Constant14.stateCode c.1))
    (kpairV M0 (encodeIntV M0 c.2.1) (simTape M0 M k))

lemma simCfgV_mem {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    M0.mem (simCfgV M0 M k) (cfgSetV M0 (n + 1)) := by
  unfold simCfgV cfgSetV
  refine (kpairV_mem_prodV M0).mpr ⟨?_, (kpairV_mem_prodV M0).mpr ⟨encodeIntV_mem M0 _, (simTape_spec M0 M k).1⟩⟩
  apply vnNatV_lt_mem
  cases ((extStep M)^[k] (extInit n)).1 with
  | none => exact Nat.lt_succ_self n
  | some q => exact Nat.lt_succ_of_lt q.isLt

lemma dc_initialConfig {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 Constant14.initialConfig (simCfgV M0 M 0) := by
  intro z
  unfold Constant14.initialConfig
  rw [ev_faf_eq M0 (et_bvar1 M0 z _)
    (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_integerZero M0) _) (et_const0 M0 (dc_emptyTape M0) _)))]
  rfl

lemma ev_nextConfig_simCfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (k : ℕ) (z' : M0.V) :
    mEv M0 ![z', simCfgV M0 M k]
      (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) ↔
      z' = simCfgV M0 M (k + 1) := by
  let z0 := simCfgV M0 M k
  have hz0 : M0.mem z0 (cfgSetV M0 (n + 1)) := simCfgV_mem M0 M k
  have hz1 : M0.mem (simCfgV M0 M (k + 1)) (cfgSetV M0 (n + 1)) := simCfgV_mem M0 M (k + 1)
  obtain ⟨hg0, happ0⟩ := simTape_spec M0 M k
  rcases hext : (extStep M)^[k] (extInit n) with ⟨qOpt, pos, T⟩
  rw [hext] at happ0
  dsimp only at happ0
  let qCode := Constant14.stateCode qOpt
  have hq : qCode < n + 1 := by
    dsimp only [qCode]
    cases qOpt with
    | none => exact Nat.lt_succ_self n
    | some q => exact Nat.lt_succ_of_lt q.isLt
  have hz0_eq : z0 = kpairV M0 (vnNatV M0 qCode) (kpairV M0 (encodeIntV M0 pos) (simTape M0 M k)) := by
    dsimp only [z0, simCfgV, qCode]; rw [hext]
  have hsym : zfcAppV M0 (simTape M0 M k) (encodeIntV M0 pos) = vnNatV M0 T.head.val := by
    have h := happ0 pos
    rw [sub_self] at h
    exact h
  let o := transLookup M qCode T.head.val
  have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
    dsimp only [o, transLookup]
    by_cases hqn : qCode < n
    · rw [dif_pos hqn, dif_pos T.head.isLt]
      exact transitionCode_bounds M ⟨qCode, hqn⟩ T.head
    · rw [dif_neg hqn]
      dsimp only
      exact ⟨Nat.lt_succ_self n, T.head.isLt, by decide⟩
  let tVal := kpairV M0 (vnNatV M0 o.1) (kpairV M0 (vnNatV M0 o.2.1) (vnNatV M0 o.2.2))
  have htVal_eq : zfcAppV M0 (instrTableV M0 M)
      (kpairV M0 (pi1V M0 z0) (zfcAppV M0 (pi2V M0 (pi2V M0 z0)) (pi1V M0 (pi2V M0 z0)))) = tVal := by
    rw [hz0_eq, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, hsym]
    exact instrTableV_app M0 M qCode T.head.val hq T.head.isLt
  -- Compute exact next state, head position, and tape
  have hnext_eq :
      let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
      simCfgV M0 M (k + 1) =
        kpairV M0 (vnNatV M0 o.1) (kpairV M0 (encodeIntV M0 pos') (simTape M0 M (k + 1))) ∧
      (zfcAppV M0 (simTape M0 M (k + 1)) (encodeIntV M0 pos) = vnNatV M0 o.2.1 ∧
       ∀ u : M0.V, M0.mem u (intSetV M0) → u ≠ encodeIntV M0 pos →
         zfcAppV M0 (simTape M0 M (k + 1)) u = zfcAppV M0 (simTape M0 M k) u) := by
    dsimp only [simCfgV]
    rw [Function.iterate_succ_apply', hext, simTape, hext]
    cases qOpt with
    | none =>
      have ho : o = (n, T.head.val, 1) := by
        dsimp only [o, qCode, Constant14.stateCode, transLookup]
        rw [dif_neg (Nat.lt_irrefl n)]
      rw [ho]
      dsimp only [extStep, simStepTape, Constant14.stateCode]
      refine ⟨by simp, hsym, fun _ _ _ => rfl⟩
    | some q =>
      have ho : o = Constant14.transitionCode M q T.head := by
        dsimp only [o, qCode, Constant14.stateCode, transLookup]
        rw [dif_pos q.isLt, dif_pos T.head.isLt]
      rw [ho]
      rcases hMq : M q T.head with _ | ⟨q', ⟨sym, d⟩⟩
      · rw [Constant14.transitionCode, extStep, simStepTape, hMq]
        dsimp only [Constant14.directionCode, Constant14.stateCode]
        refine ⟨by simp, hsym, fun _ _ _ => rfl⟩
      · cases d with
        | left =>
          rw [Constant14.transitionCode, extStep, simStepTape, hMq]
          dsimp only [Constant14.directionCode]
          refine ⟨by simp, ?_, ?_⟩
          · rw [updateTapeV_app M0 hg0 (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt) (encodeIntV_mem M0 pos),
              if_pos rfl]
          · intro u hu hne
            rw [updateTapeV_app M0 hg0 (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt) hu,
              if_neg hne]
        | right =>
          rw [Constant14.transitionCode, extStep, simStepTape, hMq]
          dsimp only [Constant14.directionCode]
          refine ⟨by simp, ?_, ?_⟩
          · rw [updateTapeV_app M0 hg0 (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt) (encodeIntV_mem M0 pos),
              if_pos rfl]
          · intro u hu hne
            rw [updateTapeV_app M0 hg0 (encodeIntV_mem M0 pos) (vnNatV_lt_mem M0 sym.isLt) hu,
              if_neg hne]
  let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
  obtain ⟨hcfg1_eq, htap1_pos, htap1_rest⟩ := hnext_eq
  -- Evaluate `Constant14.nextConfig` formula
  unfold Constant14.nextConfig
  rw [mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 z' z0 _) (et_const0 M0 (dc_configSet M0 (n + 1)) _),
      ev_faf_mem M0 (et_bvar1 M0 z' _) (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  simp only [hz0, true_and]
  rw [mEv_exs]
  refine (and_congr Iff.rfl (exists_congr fun t => (?_ : _ ↔
      (t = tVal ∧
       pi1V M0 z' = pi1V M0 t ∧
       ((pi2V M0 (pi2V M0 t) = vnNatV M0 0 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerPred.dfn) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 1 ∧ pi1V M0 (pi2V M0 z') = pi1V M0 (pi2V M0 z0)) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 2 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerSucc.dfn)) ∧
       zfcAppV M0 (pi2V M0 (pi2V M0 z')) (pi1V M0 (pi2V M0 z0)) = pi1V M0 (pi2V M0 t) ∧
       ∀ u : M0.V, M0.mem u (intSetV M0) → u ≠ pi1V M0 (pi2V M0 z0) →
         zfcAppV M0 (pi2V M0 (pi2V M0 z')) u = zfcAppV M0 (pi2V M0 (pi2V M0 z0)) u)))).trans ?_
  · rw [mEv_and, mEv_and, mEv_and, mEv_and]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [ev_faf_eq M0 (et_bvar1 M0 t _)
        (et_comp2 M0 (ev_value M0) (et_const0 M0 (dc_instructionTable M0 M) _)
          (et_comp2 M0 (ev_kpair M0)
            (et_comp1 M0 (ev_pi1 M0) (et_bvar4 M0 _ t z' z0 _))
            (et_comp2 M0 (ev_value M0)
              (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))),
        htVal_eq]
    · exact ev_faf_eq M0
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 t z' _))
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 _ t _))
    · rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and]
      refine or_congr
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
            (et_const0 M0 (dc_numeral M0 0) _))
          (ev_nest2 M0 Constant14.integerPred.dfn
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _)))))
        (or_congr
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 1) _))
            (ev_faf_eq M0
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 2) _))
            (ev_nest2 M0 Constant14.integerSucc.dfn
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))))
    · exact ev_faf_eq M0
        (et_comp2 M0 (ev_value M0)
          (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))
        (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 _ t _)))
    · rw [ev_faf_ball M0 (et_const0 M0 (dc_integers M0) _)]
      refine forall₂_congr fun u _ => ?_
      rw [mEv_imp]
      exact imp_congr
        (ev_faf_ne M0 (et_bvar1 M0 u _)
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _))))
        (ev_faf_eq M0
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 u (intSetV M0) t z' _)))
            (et_bvar1 M0 u _))
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _)))
            (et_bvar2 M0 _ u _)))
  · constructor
    · rintro ⟨hz', t, rfl, hq_eq, hdir, hwr, hrest⟩
      obtain ⟨s2, _, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hz'
      obtain ⟨p2, _, g2, hg2, rfl⟩ := (mem_prodV M0).mp hp_tail
      rw [hz0_eq] at hdir hwr hrest
      dsimp only [tVal] at hq_eq hdir hwr
      rw [pi1V_kpairV, pi1V_kpairV] at hq_eq
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hdir
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hwr
      simp only [pi2V_kpairV, pi1V_kpairV] at hrest
      rw [hcfg1_eq, hq_eq]
      congr 1; congr 1
      · have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h02 : vnNatV M0 0 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h01, h02, false_and, or_false] at hdir
          rw [ev_integerPred_encode] at hdir
          simpa [pos', hdv] using hdir
        · have h10 : vnNatV M0 1 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h12 : vnNatV M0 1 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h10, h12, false_and, false_or, or_false] at hdir
          simpa [pos', hdv] using hdir
        · have h20 : vnNatV M0 2 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h21 : vnNatV M0 2 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h20, h21, false_and, false_or] at hdir
          rw [ev_integerSucc_encode] at hdir
          simpa [pos', hdv] using hdir
      · refine funsV_ext M0 hg2 (simTape_spec M0 M (k + 1)).1 fun u hu => ?_
        by_cases hup : u = encodeIntV M0 pos
        · subst hup; rw [hwr, htap1_pos]
        · rw [hrest u hu hup, htap1_rest u hu hup]
    · rintro rfl
      refine ⟨hz1, tVal, rfl, ?_, ?_, ?_, ?_⟩
      · rw [hcfg1_eq]; dsimp only [tVal]; rw [pi1V_kpairV, pi1V_kpairV]
      · rw [hcfg1_eq, hz0_eq]; dsimp only [tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · left; refine ⟨rfl, ?_⟩
          rw [ev_integerPred_encode]; simp
        · right; left; refine ⟨rfl, ?_⟩
          simp
        · right; right; refine ⟨rfl, ?_⟩
          rw [ev_integerSucc_encode]; simp
      · rw [hcfg1_eq, hz0_eq]; dsimp only [tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        exact htap1_pos
      · intro u hu hne
        rw [hz0_eq, pi2V_kpairV, pi1V_kpairV] at hne
        rw [hcfg1_eq, hz0_eq]
        simp only [pi2V_kpairV]
        exact htap1_rest u hu hne

lemma zfcAppV_nextStepV_simCfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    zfcAppV M0 (nextStepV M0 M) (simCfgV M0 M k) = simCfgV M0 M (k + 1) := by
  apply zfcAppV_of_unique M0
  intro y
  rw [mem_nextStepV]
  constructor
  · rintro ⟨z, _, z', _, heq, hnc⟩
    obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
    exact (ev_nextConfig_simCfg M0 M k y).mp hnc
  · rintro rfl
    exact ⟨simCfgV M0 M k, simCfgV_mem M0 M k, simCfgV M0 M (k + 1), simCfgV_mem M0 M (k + 1),
      rfl, (ev_nextConfig_simCfg M0 M k (simCfgV M0 M (k + 1))).mpr rfl⟩

lemma multiStep_agrees_extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    match M.multiStep (Machine.init []) k with
    | none => ((extStep M)^[k] (extInit n)).1 = none
    | some cfg => ((extStep M)^[k] (extInit n)).1 = cfg.q ∧
                  ((extStep M)^[k] (extInit n)).2.2 = cfg.tape := by
  induction k with
  | zero =>
    simp [Machine.multiStep_zero, Machine.init, extInit, Fin.default_eq_zero]
  | succ k ih =>
    rw [Machine.multiStep_succ, Function.iterate_succ_apply']
    cases hmk : M.multiStep (Machine.init []) k with
    | none =>
      rw [hmk] at ih
      dsimp only at ih ⊢
      rcases hext : (extStep M)^[k] (extInit n) with ⟨qOpt, pos, T⟩
      rw [hext] at ih; dsimp only at ih; subst ih
      rfl
    | some cfg =>
      rw [hmk] at ih
      dsimp only [Option.bind_some] at ih ⊢
      rcases cfg with ⟨qOpt, Tk⟩
      rcases hext : (extStep M)^[k] (extInit n) with ⟨c1, pos, cT⟩
      rw [hext] at ih; dsimp only at ih
      rcases ih with ⟨rfl, rfl⟩
      cases c1 with
      | none =>
        simp [Machine.step, extStep]
      | some qk =>
        dsimp only [Machine.step, extStep]
        cases hMq : M qk cT.head with
        | none =>
          simp
        | some out =>
          rcases out with ⟨qNext, ⟨sym, d⟩⟩
          simp

theorem model_satisfies_halts {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (h : ∃ N : ℕ, M.multiStep (Machine.init []) N = none) :
    evalM M0.mem Fin.elim0 Empty.elim (Constant14.halts M) := by
  obtain ⟨N, hN⟩ := h
  have hnone : ((extStep M)^[N] (extInit n)).1 = none := by
    have h1 := multiStep_agrees_extStep M N
    rw [hN] at h1
    exact h1
  let cN := (extStep M)^[N] (extInit n)
  let mVal := encodeIntV M0 cN.2.1
  let gVal := simTape M0 M N
  have htarget_eq : kpairV M0 (vnNatV M0 n) (kpairV M0 mVal gVal) = simCfgV M0 M N := by
    dsimp only [simCfgV, mVal, gVal, cN]
    rw [hnone]
    rfl
  change mEv M0 (Fin.elim0 : Fin 0 → M0.V) (Constant14.halts M)
  rw [mEv_e0 M0 (Fin.elim0 : Fin 0 → M0.V) ![]]
  unfold Constant14.halts
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_integers M0) ![])]
  refine ⟨mVal, encodeIntV_mem M0 _, ?_⟩
  rw [ev_faf_bexs M0
    (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _))]
  refine ⟨gVal, (simTape_spec M0 M N).1, ?_⟩
  have htarget : EvalTermAt M0 (gVal :> funsV M0 (intSetV M0) (vnNatV M0 2) :> mVal :> intSetV M0 :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      (simCfgV M0 M N) := by
    rw [← htarget_eq]
    exact et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 n) _)
      (et_comp2 M0 (ev_kpair M0) (et_bvar3 M0 gVal _ mVal _) (et_bvar1 M0 gVal _))
  rw [mEv_all]
  intro t
  rw [mEv_imp]
  intro ht
  have ht_eq : t = simCfgV M0 M N := (htarget t).mp ht
  subst ht_eq
  rw [mEv_all]
  intro O
  rw [mEv_imp]
  intro hO_nest
  rw [ev_nestFunc2_raw M0 Constant14.orbit
    (et_const0 M0 (dc_nextStep M0 M) _) (et_const0 M0 (dc_initialConfig M0 M) _) O] at hO_nest
  unfold Constant14.orbit at hO_nest
  rw [mEv_and] at hO_nest
  have hO_mem := hO_nest.2
  rw [mEv_all] at hO_mem
  have hO_t := hO_mem (simCfgV M0 M N)
  rw [mEv_iff,
      ev_faf_mem M0 (et_bvar1 M0 (simCfgV M0 M N) _) (et_bvar3 M0 _ (simCfgV M0 M N) O _)] at hO_t
  refine hO_t.mpr ?_
  rw [mEv_all]
  intro A
  rw [mEv_imp, mEv_and]
  rintro ⟨hA0_raw, hAstep_raw⟩
  have hA0 : M0.mem (simCfgV M0 M 0) A :=
    (ev_faf_mem M0 (et_bvar5 M0 A (simCfgV M0 M N) O (nextStepV M0 M) (simCfgV M0 M 0) _)
      (et_bvar2 M0 _ A _)).mp hA0_raw
  rw [ev_faf_ball M0 (et_bvar1 M0 A _)] at hAstep_raw
  have hAstep : ∀ y : M0.V, M0.mem y A → M0.mem (zfcAppV M0 (nextStepV M0 M) y) A := by
    intro y hy
    exact (ev_faf_mem M0
      (et_comp2 M0 (ev_value M0) (et_bvar6 M0 y A A (simCfgV M0 M N) O (nextStepV M0 M) _) (et_bvar1 M0 y _))
      (et_bvar4 M0 _ y A A _)).mp (hAstep_raw y hy)
  have hAk : ∀ k : ℕ, M0.mem (simCfgV M0 M k) A := by
    intro k
    induction k with
    | zero => exact hA0
    | succ k ih =>
      rw [← zfcAppV_nextStepV_simCfg M0 M k]
      exact hAstep _ ih
  exact (ev_faf_mem M0 (et_bvar2 M0 A (simCfgV M0 M N) _) (et_bvar2 M0 _ A _)).mpr (hAk N)

end WithModel

end C14Stage2

theorem C14Stage2.zfc_proves_halts {n : ℕ} [NeZero n] (M : Turing.BusyBeaver.Machine (Fin 2) (Fin n))
    (h : ∃ N : ℕ, M.multiStep (Turing.BusyBeaver.Machine.init []) N = none) :
    FFL.Entailment.Provable FFL.FirstOrder.SetTheory.ZermeloFraenkelChoice (Constant14.halts M) :=
  C14Completeness.zfc_complete (Constant14.halts M) fun V mem hZFC =>
    C14Stage2.model_satisfies_halts ⟨V, mem, hZFC⟩ M h


-- Reused from proofs/Constant14.c14_ge_4.R1.H3.lean at 1dbce226fbc8adc1c5c30347b7adb92746bacdfc.

/-!
# Proof of `Constant14.c14_ge_4.R1.H3`

We prove semantic faithfulness of `Constant14.halts M` in the standard model `ZFSet.{0}`:
for any truth valuation `tr` satisfying Tarski's clauses on `ZFSet.{0}` and any non-halting
two-symbol Turing machine `M`, `¬ tr Fin.elim0 (Constant14.halts M)`.

The proof proceeds in four stages:
1. Structural induction on closed formulas (`Semisentence ℒₛₑₜ m`) shows that any `tr` obeying the
   nine Tarski clauses agrees with the canonical valuation `exEv.choose` from the `R1` reduction.
2. A lightweight `EvalTermAt` combinator layer evaluates formula-as-function (`nestFormulae` and
   `nestFormulaeFunc`) expressions directly to Lean operations on `ZFSet.{0}`.
3. We evaluate all set-theoretic encodings in `Constant14` (von Neumann numerals, `ω`, Kuratowski
   pairs and projections, set functions and application, encoded integers, transition tables,
   configurations, `nextConfig`, `nextStep`, `orbit`, and `halts`).
4. Instantiating `orbit` at the `ZFSet.range` of the encoded Lean simulation trajectory `extStep M`
   shows that if `Constant14.halts M` held in `ZFSet.{0}`, some step `k` would reach state code `n`
   (`none`), contradicting `¬ M.IsHalting` via `Machine.exists_of_not_haltsAfter`.
-/

namespace C14H3Proof

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver
open OMA.R_Constant14_c14_ge_4_R1
open scoped Classical

/- ## Section 1: Uniqueness of Tarski Truth Valuations on Closed Set-Theory Formulas -/

private noncomputable def stdTv {m : ℕ} (e : Fin m → ZFSet.{0})
    (t : Semiterm ℒₛₑₜ Empty m) : ZFSet.{0} :=
  exTv.choose e (Empty.elim : Empty → ZFSet.{0}) t

private def stdEv {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ m) : Prop :=
  exEv.choose e (Empty.elim : Empty → ZFSet.{0}) φ

private lemma stdEv_and {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ ⋏ ψ) ↔ stdEv e φ ∧ stdEv e ψ :=
  ev_and' e Empty.elim φ ψ

private lemma stdEv_or {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ ⋎ ψ) ↔ stdEv e φ ∨ stdEv e ψ :=
  ev_or' e Empty.elim φ ψ

private lemma stdEv_imp {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ 🡒 ψ) ↔ (stdEv e φ → stdEv e ψ) :=
  ev_imp' e Empty.elim φ ψ

private lemma stdEv_iff {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m) :
    stdEv e (φ 🡘 ψ) ↔ (stdEv e φ ↔ stdEv e ψ) :=
  ev_iff' e Empty.elim φ ψ

private lemma stdEv_all {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (∀¹ φ) ↔ ∀ d : ZFSet.{0}, stdEv (d :> e) φ :=
  ev_all' e Empty.elim φ

private lemma stdEv_exs {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (∃¹ φ) ↔ ∃ d : ZFSet.{0}, stdEv (d :> e) φ :=
  ev_exs' e Empty.elim φ

private lemma stdEv_eq {m : ℕ} (e : Fin m → ZFSet.{0}) (t₁ t₂ : Semiterm ℒₛₑₜ Empty m) :
    stdEv e (op(=).operator ![t₁, t₂]) ↔ stdTv e t₁ = stdTv e t₂ :=
  ev_eq' e Empty.elim t₁ t₂

private lemma stdEv_mem {m : ℕ} (e : Fin m → ZFSet.{0}) (t₁ t₂ : Semiterm ℒₛₑₜ Empty m) :
    stdEv e (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔ stdTv e t₁ ∈ stdTv e t₂ :=
  ev_mem' e Empty.elim t₁ t₂

private lemma stdEv_ballMem {m : ℕ} (e : Fin m → ZFSet.{0}) (t : Semiterm ℒₛₑₜ Empty m)
    (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (Semiformula.ballMem t φ) ↔ ∀ d ∈ stdTv e t, stdEv (d :> e) φ :=
  ev_ballMem e Empty.elim t φ

private lemma stdEv_bexsMem {m : ℕ} (e : Fin m → ZFSet.{0}) (t : Semiterm ℒₛₑₜ Empty m)
    (φ : Semisentence ℒₛₑₜ (m + 1)) :
    stdEv e (Semiformula.bexsMem t φ) ↔ ∃ d ∈ stdTv e t, stdEv (d :> e) φ :=
  ev_bexsMem e Empty.elim t φ

private lemma stdTv_bvar {m : ℕ} (e : Fin m → ZFSet.{0}) (i : Fin m) :
    stdTv e (#i) = e i :=
  tval_bvar e Empty.elim i

private lemma stdEv_subst1 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 1)
    (i₀ : Fin m) :
    stdEv e (φ ⇜ ![#i₀]) ↔ stdEv ![e i₀] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k; simp

private lemma stdEv_subst2 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 2)
    (i₀ i₁ : Fin m) :
    stdEv e (φ ⇜ ![#i₀, #i₁]) ↔ stdEv ![e i₀, e i₁] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k <;> simp

private lemma stdEv_subst3 {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence 3)
    (i₀ i₁ i₂ : Fin m) :
    stdEv e (φ ⇜ ![#i₀, #i₁, #i₂]) ↔ stdEv ![e i₀, e i₁, e i₂] φ := by
  unfold stdEv
  rw [ev_subst']
  refine ev_congr φ ?_ rfl
  funext k; fin_cases k <;> simp

private lemma closed_term_eq_bvar {m : ℕ} (t : Semiterm ℒₛₑₜ Empty m) :
    ∃ i : Fin m, t = Semiterm.bvar i := by
  cases t with
  | bvar i => exact ⟨i, rfl⟩
  | fvar x => exact x.elim
  | func f _ => exact (f : Empty).elim

private lemma closed_vec2_eq_bvars {m : ℕ} (v : Fin 2 → Semiterm ℒₛₑₜ Empty m) :
    ∃ i j : Fin m, v = ![Semiterm.bvar i, Semiterm.bvar j] := by
  obtain ⟨i, hi⟩ := closed_term_eq_bvar (v 0)
  obtain ⟨j, hj⟩ := closed_term_eq_bvar (v 1)
  refine ⟨i, j, ?_⟩
  funext k
  fin_cases k
  · exact hi
  · exact hj

private lemma tr_rel_iff_stdEv
    (tr : ∀ {m : ℕ}, (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop)
    (heq : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.eq ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i = e j)
    (hmem : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.mem ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i ∈ e j)
    {m k : ℕ} (e : Fin m → ZFSet.{0}) (r : Language.Set.Rel k)
    (v : Fin k → Semiterm ℒₛₑₜ Empty m) :
    tr e (Semiformula.rel r v) ↔ stdEv e (Semiformula.rel r v) := by
  cases r with
  | eq =>
    obtain ⟨i, j, rfl⟩ := closed_vec2_eq_bvars v
    unfold stdEv
    rw [heq e i j, ev_rel_eq_c]
    simp
  | mem =>
    obtain ⟨i, j, rfl⟩ := closed_vec2_eq_bvars v
    unfold stdEv
    rw [hmem e i j, ev_rel_mem_c]
    simp

private lemma tr_iff_stdEv
    (tr : ∀ {m : ℕ}, (Fin m → ZFSet.{0}) → Semisentence ℒₛₑₜ m → Prop)
    (hverum : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}), tr e Semiformula.verum)
    (hfalsum : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}), ¬ tr e Semiformula.falsum)
    (heq : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.eq ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i = e j)
    (hmem : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (i j : Fin m),
      tr e (Semiformula.rel Language.Set.Rel.mem ![Semiterm.bvar i, Semiterm.bvar j]) ↔ e i ∈ e j)
    (hnrel : ∀ {m k : ℕ} (e : Fin m → ZFSet.{0}) (r : Language.Set.Rel k)
      (v : Fin k → Semiterm ℒₛₑₜ Empty m),
      tr e (Semiformula.nrel r v) ↔ ¬ tr e (Semiformula.rel r v))
    (hand : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m),
      tr e (Semiformula.and φ ψ) ↔ tr e φ ∧ tr e ψ)
    (hor : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ ψ : Semisentence ℒₛₑₜ m),
      tr e (Semiformula.or φ ψ) ↔ tr e φ ∨ tr e ψ)
    (hall : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)),
      tr e (Semiformula.all φ) ↔ ∀ d, tr (Matrix.vecCons d e) φ)
    (hexs : ∀ {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : Semisentence ℒₛₑₜ (m + 1)),
      tr e (Semiformula.exs φ) ↔ ∃ d, tr (Matrix.vecCons d e) φ) :
    ∀ {m : ℕ} (φ : Semisentence ℒₛₑₜ m) (e : Fin m → ZFSet.{0}),
      tr e φ ↔ stdEv e φ := by
  intro m φ
  induction φ with
  | verum =>
    intro e
    unfold stdEv
    rw [ev_verum_c]
    exact ⟨fun _ => trivial, fun _ => hverum e⟩
  | falsum =>
    intro e
    unfold stdEv
    rw [ev_falsum_c]
    exact ⟨fun h => hfalsum e h, False.elim⟩
  | rel r v =>
    intro e
    exact tr_rel_iff_stdEv tr heq hmem e r v
  | nrel r v =>
    intro e
    unfold stdEv
    rw [hnrel e r v, ev_nrel_c]
    exact not_congr (tr_rel_iff_stdEv tr heq hmem e r v)
  | and φ ψ ih1 ih2 =>
    intro e
    unfold stdEv at *
    rw [hand e φ ψ, ev_and_c]
    exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 =>
    intro e
    unfold stdEv at *
    rw [hor e φ ψ, ev_or_c]
    exact or_congr (ih1 e) (ih2 e)
  | all φ ih =>
    intro e
    unfold stdEv at *
    rw [hall e φ, ev_all_c]
    exact forall_congr' fun d => ih (Matrix.vecCons d e)
  | exs φ ih =>
    intro e
    unfold stdEv at *
    rw [hexs e φ, ev_exs_c]
    exact exists_congr fun d => ih (Matrix.vecCons d e)

/- ## Section 2: `EvalTermAt` Combinators for Formula-as-Function Expressions -/

private def EvalTermAt {m : ℕ} (e : Fin m → ZFSet.{0}) (Ψ : SetTheorySemisentence (m + 1))
    (val : ZFSet.{0}) : Prop :=
  ∀ y : ZFSet.{0}, stdEv (y :> e) Ψ ↔ y = val

private def DefinesConst (Ψ : SetTheorySemisentence 1) (c : ZFSet.{0}) : Prop :=
  ∀ y : ZFSet.{0}, stdEv ![y] Ψ ↔ y = c

private lemma stdEv_e0 (e1 e2 : Fin 0 → ZFSet.{0}) (φ : SetTheorySemisentence 0) :
    stdEv e1 φ ↔ stdEv e2 φ := by
  rw [Subsingleton.elim e1 e2]

private lemma stdEv_e1 (y : ZFSet.{0}) (e : Fin 0 → ZFSet.{0}) (φ : SetTheorySemisentence 1) :
    stdEv (y :> e) φ ↔ stdEv ![y] φ := by
  rw [Subsingleton.elim e ![]]

private lemma et_bvar_succ {m : ℕ} (e : Fin m → ZFSet.{0}) (i : Fin m) :
    EvalTermAt e (op(=).operator (#0 :> #(i.succ) :> ![])) (e i) := by
  intro y
  unfold stdEv
  rw [ev_eq']
  simp [tval_bvar]

private lemma et_bvar1 {m : ℕ} (a : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> e) (op(=).operator (#0 :> #1 :> ![])) a :=
  et_bvar_succ (a :> e) 0

private lemma et_bvar2 {m : ℕ} (a b : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> e) (op(=).operator (#0 :> #2 :> ![])) b :=
  et_bvar_succ (a :> b :> e) 1

private lemma et_bvar3 {m : ℕ} (a b c : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> e) (op(=).operator (#0 :> #3 :> ![])) c :=
  et_bvar_succ (a :> b :> c :> e) 2

private lemma et_bvar4 {m : ℕ} (a b c d : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> e) (op(=).operator (#0 :> #4 :> ![])) d :=
  et_bvar_succ (a :> b :> c :> d :> e) 3

private lemma et_bvar5 {m : ℕ} (a b c d f : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> f :> e) (op(=).operator (#0 :> #5 :> ![])) f :=
  et_bvar_succ (a :> b :> c :> d :> f :> e) 4

private lemma et_bvar6 {m : ℕ} (a b c d f g : ZFSet.{0}) (e : Fin m → ZFSet.{0}) :
    EvalTermAt (a :> b :> c :> d :> f :> g :> e) (op(=).operator (#0 :> #6 :> ![])) g :=
  et_bvar_succ (a :> b :> c :> d :> f :> g :> e) 5

private lemma ev_nestFunc0_raw {m : ℕ} (φ : SetTheorySemisentence 1) (y : ZFSet.{0})
    (e : Fin m → ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![]) ↔ stdEv ![y] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_imp', ev_top', ev_subst']
  simp only [true_imp_iff]
  refine ev_congr φ ?_ rfl
  funext i
  fin_cases i
  simp [Fin.addNat, tval_bvar]

private lemma et_const0 {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : ZFSet.{0}}
    (hΨ : DefinesConst Ψ c) (e : Fin m → ZFSet.{0}) :
    EvalTermAt e (Semiformula.nestFormulaeFunc Ψ ![]) c := by
  intro y
  rw [ev_nestFunc0_raw]
  exact hΨ y

private lemma ev_nestFunc1_raw {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (y : ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀]) ↔ stdEv ![y, v₀] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₀ : ZFSet.{0}, d₀ = v₀ → stdEv ![y, d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [ev_imp', ev_and', ev_top', and_true, ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin 1).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin 2 =>
      exTv.choose (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 1) :> fun i : Fin 1 => #(i.addCast m.succ)) k)) =
      ![y, d₀] := by
    funext k
    fin_cases k <;> simp [Fin.addNat, Fin.addCast, tval_bvar]
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

private lemma et_comp1 {m : ℕ} {φ : SetTheorySemisentence 2} {G : ZFSet.{0} → ZFSet.{0}}
    (hφ : ∀ y x₀, stdEv ![y, x₀] φ ↔ y = G x₀)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) :
    EvalTermAt e (Semiformula.nestFormulaeFunc φ ![Ψ₀]) (G v₀) := by
  intro y
  rw [ev_nestFunc1_raw φ h₀ y, hφ y v₀]

private lemma ev_nestFunc2_raw {m : ℕ} (φ : SetTheorySemisentence 3)
    {e : Fin m → ZFSet.{0}}
    {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) (y : ZFSet.{0}) :
    stdEv (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) ↔ stdEv ![y, v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₁ d₀ : ZFSet.{0}, (d₀ = v₀ ∧ d₁ = v₁) → stdEv ![y, d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [ev_all']
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [ev_imp', ev_and', ev_and', ev_top', and_true, ev_subst', ev_subst', ev_subst']
  have he_psi0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_psi1 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((1 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [h1, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_phi : (fun k : Fin 3 =>
      exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 2) :> fun i : Fin 2 => #(i.addCast m.succ)) k)) =
      ![y, d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · simp [Fin.addNat, tval_bvar]
    · simp [Fin.addCast, tval_bvar]
    · change exTv.choose (d₀ :> d₁ :> y :> e) Empty.elim (#((1 : Fin 2).addCast m.succ)) = d₁
      simp [h1, tval_bvar]
  rw [he_psi0, he_psi1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

private lemma et_comp2 {m : ℕ} {φ : SetTheorySemisentence 3}
    {G : ZFSet.{0} → ZFSet.{0} → ZFSet.{0}}
    (hφ : ∀ y x₀ x₁, stdEv ![y, x₀, x₁] φ ↔ y = G x₀ x₁)
    {e : Fin m → ZFSet.{0}} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) :
    EvalTermAt e (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) (G v₀ v₁) := by
  intro y
  rw [ev_nestFunc2_raw φ h₀ h₁ y, hφ y v₀ v₁]

private lemma ev_nest1 {m : ℕ} (φ : SetTheorySemisentence 1)
    {e : Fin m → ZFSet.{0}} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) :
    stdEv e (Semiformula.nestFormulae φ ![Ψ₀]) ↔ stdEv ![v₀] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₀ : ZFSet.{0}, d₀ = v₀ → stdEv ![d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [ev_imp', ev_and', ev_top', and_true, ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> e) Empty.elim
        ((#((0 : Fin 1).addCast m) :> fun j : Fin m => #(j.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin 1 =>
      exTv.choose (d₀ :> e) Empty.elim (#(k.addCast m))) = ![d₀] := by
    funext k
    fin_cases k
    simp [Fin.addCast, tval_bvar]
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

private lemma ev_nest2 {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → ZFSet.{0}} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : ZFSet.{0}}
    (h₀ : EvalTermAt e Ψ₀ v₀) (h₁ : EvalTermAt e Ψ₁ v₁) :
    stdEv e (Semiformula.nestFormulae φ ![Ψ₀, Ψ₁]) ↔ stdEv ![v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj, stdEv]
  rw [ev_all']
  refine (?_ : _ ↔ ∀ d₁ d₀ : ZFSet.{0}, (d₀ = v₀ ∧ d₁ = v₁) → stdEv ![d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [ev_all']
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [ev_imp', ev_and', ev_and', ev_top', and_true, ev_subst', ev_subst', ev_subst']
  have he0 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim
        ((#((0 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Fin.addCast, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he1 : (fun k : Fin (m + 1) =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim
        ((#((1 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [h1, tval_bvar]
    · simp [Fin.addNat, tval_bvar]
  have he_phi : (fun k : Fin 2 =>
      exTv.choose (d₀ :> d₁ :> e) Empty.elim (#(k.addCast m))) = ![d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · simp [Fin.addCast, tval_bvar]
    · change exTv.choose (d₀ :> d₁ :> e) Empty.elim (#((1 : Fin 2).addCast m)) = d₁
      simp [h1, tval_bvar]
  rw [he0, he1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

private lemma ev_faf_eq {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ = v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_eq'] at hv2
    simpa [tval_bvar] using hv2
  · intro heq d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_eq']
    simpa [tval_bvar] using heq

private lemma ev_faf_ne {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ ≠ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_not', ev_eq'] at hv2
    simpa [tval_bvar] using hv2
  · intro hne d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_not', ev_eq']
    simpa [tval_bvar] using hne

private lemma ev_faf_mem {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      v₁ ∈ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_mem'] at hv2
    simpa [tval_bvar] using hv2
  · intro hmem d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_mem']
    simpa [tval_bvar] using hmem

private lemma ev_faf_notMem {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : ZFSet.{0}} (h₁ : EvalTermAt e T₁ v₁) (h₂ : EvalTermAt (v₁ :> e) T₂ v₂) :
    stdEv e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      v₁ ∉ v₂ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_all'] at hv1
    have hv2 := (ev_imp' _ _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rw [ev_not', ev_mem'] at hv2
    simpa [tval_bvar] using hv2
  · intro hnm d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_all']
    intro d₂
    rw [ev_imp']
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [ev_not', ev_mem']
    simpa [tval_bvar] using hnm

private lemma ev_faf_ball {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : ZFSet.{0}}
    (h₁ : EvalTermAt e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    stdEv e (∀¹ (T₁ 🡒 Semiformula.ballMem (#0) φ)) ↔
      ∀ x ∈ v₁, stdEv (x :> v₁ :> e) φ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h x hx
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_ballMem, tval_bvar] at hv1
    exact hv1 x hx
  · intro h d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_ballMem, tval_bvar]
    exact h

private lemma ev_faf_bexs {m : ℕ} {e : Fin m → ZFSet.{0}}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : ZFSet.{0}}
    (h₁ : EvalTermAt e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    stdEv e (∀¹ (T₁ 🡒 Semiformula.bexsMem (#0) φ)) ↔
      ∃ x ∈ v₁, stdEv (x :> v₁ :> e) φ := by
  unfold stdEv
  rw [ev_all']
  constructor
  · intro h
    have hv1 := (ev_imp' _ _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [ev_bexsMem, tval_bvar] at hv1
    exact hv1
  · intro h d₁
    rw [ev_imp']
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [ev_bexsMem, tval_bvar]
    exact h

private lemma ev_existsUnique {m : ℕ} (e : Fin m → ZFSet.{0}) (φ : SetTheorySemisentence (m + 1)) :
    stdEv e (∃¹! φ) ↔ ∃! y, stdEv (y :> e) φ := by
  unfold Semiformula.existsUnique stdEv ExistsUnique
  rw [ev_exs']
  refine exists_congr fun y => ?_
  rw [ev_and', ev_subst', ev_all']
  have he1 : (fun k : Fin (m + 1) =>
      exTv.choose (y :> e) Empty.elim
        ((#0 :> fun x : Fin m => #(BinderNotation.finSuccItr x 1)) k)) = (y :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [tval_bvar]
    · simp [BinderNotation.finSuccItr, tval_bvar]
  rw [he1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp', ev_subst', ev_eq']
  have he2 : (fun k : Fin (m + 1) =>
      exTv.choose (z :> y :> e) Empty.elim
        ((#0 :> fun x : Fin m => #(BinderNotation.finSuccItr x 2)) k)) = (z :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [tval_bvar]
    · simp [BinderNotation.finSuccItr, tval_bvar]
  rw [he2]
  simp [tval_bvar]

/- ## Section 3: Von Neumann Ordinals, Pairs, Projections, Functions, and Encoded Integers -/

private def vnNat : ℕ → ZFSet.{0}
  | 0 => ∅
  | k + 1 => insert (vnNat k) (vnNat k)

private noncomputable def vnOmega : ZFSet.{0} := ZFSet.range vnNat

private lemma mem_vnNat_iff {x : ZFSet.{0}} {m : ℕ} :
    x ∈ vnNat m ↔ ∃ k < m, x = vnNat k := by
  induction m with
  | zero =>
    simp [vnNat]
  | succ m ih =>
    simp only [vnNat, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hlt, rfl⟩

private lemma vnNat_lt_mem {a b : ℕ} (h : a < b) : vnNat a ∈ vnNat b :=
  mem_vnNat_iff.mpr ⟨a, h, rfl⟩

private lemma vnNat_injective : Function.Injective vnNat := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hm : vnNat a ∈ vnNat b := vnNat_lt_mem hlt
    rw [← hab] at hm
    exact False.elim (ZFSet.mem_irrefl _ hm)
  · rfl
  · have hm : vnNat b ∈ vnNat a := vnNat_lt_mem hgt
    rw [hab] at hm
    exact False.elim (ZFSet.mem_irrefl _ hm)

private lemma mem_vnOmega_iff_inductive (x : ZFSet.{0}) :
    x ∈ vnOmega ↔ ∀ I : ZFSet.{0}, (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) → x ∈ I := by
  unfold vnOmega
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨k, rfl⟩ I ⟨h0, hsucc⟩
    induction k with
    | zero => exact h0
    | succ k ih => exact hsucc (vnNat k) ih
  · intro h
    apply ZFSet.mem_range.mp
    refine h (ZFSet.range vnNat) ⟨⟨0, rfl⟩ |> ZFSet.mem_range.mpr, ?_⟩
    intro y hy
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hy
    exact ZFSet.mem_range.mpr ⟨k + 1, rfl⟩

/- Basic `SetTheory` definitions -/

private lemma ev_isEmpty (x : ZFSet.{0}) : stdEv ![x] SetTheory.isEmpty ↔ x = ∅ := by
  unfold SetTheory.isEmpty stdEv
  simp [ZFSet.eq_empty]

private lemma ev_isNonempty (x : ZFSet.{0}) : stdEv ![x] SetTheory.isNonempty ↔ x.Nonempty := by
  unfold SetTheory.isNonempty stdEv
  rw [ev_exs']
  refine exists_congr fun y => ?_
  rw [ev_mem']
  simp

private lemma ev_isSubsetOf (x y : ZFSet.{0}) : stdEv ![x, y] SetTheory.isSubsetOf ↔ x ⊆ y := by
  unfold SetTheory.isSubsetOf stdEv
  simp [ZFSet.subset_def]

private lemma ev_doubleton (p x y : ZFSet.{0}) :
    stdEv ![p, x, y] SetTheory.doubleton.dfn ↔ p = ({x, y} : ZFSet.{0}) := by
  unfold SetTheory.doubleton.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ p ↔ z = x ∨ z = y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_or, stdEv_eq, stdEv_eq]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    · rintro rfl z
      rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]

private lemma ev_singleton (p x : ZFSet.{0}) :
    stdEv ![p, x] SetTheory.singleton.dfn ↔ p = ({x} : ZFSet.{0}) := by
  unfold SetTheory.singleton.dfn
  exact (stdEv_subst3 _ _ _ _ _).trans
    ((ev_doubleton p x x).trans (by rw [ZFSet.pair_eq_singleton]))

private lemma ev_sUnion (u x : ZFSet.{0}) :
    stdEv ![u, x] SetTheory.sUnion.dfn ↔ u = ZFSet.sUnion x := by
  unfold SetTheory.sUnion.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ u ↔ ∃ y ∈ x, z ∈ y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_bexsMem]
    simp only [stdTv_bvar]
    exact iff_congr Iff.rfl (exists_congr fun y => and_congr_right fun _ => by
      rw [stdEv_mem]; simp only [stdTv_bvar]; rfl)
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_sUnion]
    · rintro rfl z
      rw [ZFSet.mem_sUnion]

private lemma ev_union (u x y : ZFSet.{0}) :
    stdEv ![u, x, y] SetTheory.union.dfn ↔ u = x ∪ y := by
  unfold SetTheory.union.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ d : ZFSet.{0}, d = ({x, y} : ZFSet.{0}) → u = ZFSet.sUnion d).trans ?_
  · refine forall_congr' fun d => ?_
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton d x y))
      ((stdEv_subst2 _ _ _ _).trans (ev_sUnion u d))
  · rw [← ZFSet.sUnion_pair]
    exact ⟨fun h => h ({x, y} : ZFSet.{0}) rfl, fun h d hd => hd ▸ h⟩

private lemma ev_insert (u x y : ZFSet.{0}) :
    stdEv ![u, x, y] SetTheory.insert.dfn ↔ u = insert x y := by
  unfold SetTheory.insert.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ s : ZFSet.{0}, s = ({x} : ZFSet.{0}) → u = s ∪ y).trans ?_
  · refine forall_congr' fun s => ?_
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst2 _ _ _ _).trans (ev_singleton s x))
      ((stdEv_subst3 _ _ _ _ _).trans (ev_union u s y))
  · rw [ZFSet.insert_eq]
    exact ⟨fun h => h ({x} : ZFSet.{0}) rfl, fun h s hs => hs ▸ h⟩

private lemma ev_sInter (u x : ZFSet.{0}) :
    stdEv ![u, x] SetTheory.sInter.dfn ↔ u = ZFSet.sInter x := by
  unfold SetTheory.sInter.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ u ↔ x.Nonempty ∧ ∀ y ∈ x, z ∈ y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_and, stdEv_ballMem]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (and_congr ((stdEv_subst1 _ _ _).trans (ev_isNonempty x)) ?_)
    exact forall₂_congr fun y _ => by rw [stdEv_mem]; simp only [stdTv_bvar]; rfl
  · rcases ZFSet.eq_empty_or_nonempty x with rfl | hne
    · simp only [ZFSet.not_nonempty_empty, false_and, iff_false, ZFSet.sInter_empty, ZFSet.eq_empty]
    · constructor
      · intro h
        ext z
        rw [h z, ZFSet.mem_sInter hne]
        exact ⟨And.right, fun hall => ⟨hne, hall⟩⟩
      · rintro rfl z
        rw [ZFSet.mem_sInter hne]
        exact ⟨fun hall => ⟨hne, hall⟩, And.right⟩

private lemma ev_kpair (k x y : ZFSet.{0}) :
    stdEv ![k, x, y] SetTheory.kpair.dfn ↔ k = ZFSet.pair x y := by
  unfold SetTheory.kpair.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ x' : ZFSet.{0}, x' = ({x} : ZFSet.{0}) →
      ∀ z : ZFSet.{0}, z = ({x, y} : ZFSet.{0}) → k = ({x', z} : ZFSet.{0})).trans ?_
  · refine forall_congr' fun x' => ?_
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_singleton x' x)) (forall_congr' fun z => ?_)
    rw [stdEv_imp]
    exact imp_congr
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton z x y))
      ((stdEv_subst3 _ _ _ _ _).trans (ev_doubleton k x' z))
  · unfold ZFSet.pair
    exact ⟨fun h => h ({x} : ZFSet.{0}) rfl ({x, y} : ZFSet.{0}) rfl,
      fun h x' hx' z hz => by subst hx' hz; exact h⟩

private def pi1Val (w : ZFSet.{0}) : ZFSet.{0} := ZFSet.sUnion (ZFSet.sInter w)

private def pi2Val (w : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sUnion ((ZFSet.sUnion w).sep (fun z => z ∈ ZFSet.sInter w → ZFSet.sUnion w = ZFSet.sInter w))

private lemma sInter_kpair (a b : ZFSet.{0}) :
    ZFSet.sInter (ZFSet.pair a b) = ({a} : ZFSet.{0}) := by
  have hne : (ZFSet.pair a b).Nonempty := ⟨({a} : ZFSet.{0}), by simp [ZFSet.pair]⟩
  ext z
  rw [ZFSet.mem_sInter hne, ZFSet.mem_singleton]
  constructor
  · intro h
    exact ZFSet.mem_singleton.mp (h ({a} : ZFSet.{0}) (by simp [ZFSet.pair]))
  · intro hza y hy
    subst hza
    have hy' : y = ({z} : ZFSet.{0}) ∨ y = ({z, b} : ZFSet.{0}) := by
      simpa [ZFSet.pair] using hy
    rcases hy' with rfl | rfl <;> simp

private lemma sUnion_kpair (a b : ZFSet.{0}) :
    ZFSet.sUnion (ZFSet.pair a b) = ({a, b} : ZFSet.{0}) := by
  ext z
  simp only [ZFSet.pair, ZFSet.mem_sUnion, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨w, (rfl | rfl), hz⟩
    · exact Or.inl (ZFSet.mem_singleton.mp hz)
    · simpa [ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hz
  · rintro (hza | hzb)
    · subst hza
      exact ⟨({z} : ZFSet.{0}), Or.inl rfl, ZFSet.mem_singleton.mpr rfl⟩
    · subst hzb
      exact ⟨({a, z} : ZFSet.{0}), Or.inr rfl, by simp⟩

private lemma pi1Val_pair (a b : ZFSet.{0}) : pi1Val (ZFSet.pair a b) = a := by
  unfold pi1Val
  rw [sInter_kpair, ZFSet.sUnion_singleton]

private lemma pi2Val_pair (a b : ZFSet.{0}) : pi2Val (ZFSet.pair a b) = b := by
  unfold pi2Val
  rw [sUnion_kpair, sInter_kpair]
  by_cases hab : a = b
  · subst hab
    have hsep : ({a, a} : ZFSet.{0}).sep
        (fun z => z ∈ ({a} : ZFSet.{0}) → ({a, a} : ZFSet.{0}) = ({a} : ZFSet.{0})) =
        ({a} : ZFSet.{0}) := by
      ext z
      simp [ZFSet.pair_eq_singleton]
    rw [hsep, ZFSet.sUnion_singleton]
  · have hne_ui : ({a, b} : ZFSet.{0}) ≠ ({a} : ZFSet.{0}) := by
      intro heq
      have hb : b ∈ ({a} : ZFSet.{0}) := heq ▸ (by simp : b ∈ ({a, b} : ZFSet.{0}))
      exact hab (ZFSet.mem_singleton.mp hb).symm
    have hsep : ({a, b} : ZFSet.{0}).sep
        (fun z => z ∈ ({a} : ZFSet.{0}) → ({a, b} : ZFSet.{0}) = ({a} : ZFSet.{0})) =
        ({b} : ZFSet.{0}) := by
      ext z
      simp only [ZFSet.mem_sep, ZFSet.mem_insert_iff, ZFSet.mem_singleton, hne_ui, imp_false]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2,
        fun hz => ⟨Or.inr hz, fun hza => hab (hza.symm.trans hz)⟩⟩
    rw [hsep, ZFSet.sUnion_singleton]

private lemma ev_pi1 (p w : ZFSet.{0}) :
    stdEv ![p, w] SetTheory.kpair.π₁.dfn ↔ p = pi1Val w := by
  unfold SetTheory.kpair.π₁.dfn pi1Val
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ i : ZFSet.{0}, i = ZFSet.sInter w → p = ZFSet.sUnion i).trans
    ⟨fun h => h (ZFSet.sInter w) rfl, fun h i hi => hi ▸ h⟩
  refine forall_congr' fun i => ?_
  rw [stdEv_imp]
  exact imp_congr
    ((stdEv_subst2 _ _ _ _).trans (ev_sInter i w))
    ((stdEv_subst2 _ _ _ _).trans (ev_sUnion p i))

private lemma ev_pi2 (p w : ZFSet.{0}) :
    stdEv ![p, w] SetTheory.kpair.π₂.dfn ↔ p = pi2Val w := by
  unfold SetTheory.kpair.π₂.dfn pi2Val
  rw [stdEv_all]
  let u0 := ZFSet.sUnion w
  let i0 := ZFSet.sInter w
  let s0 := u0.sep (fun z => z ∈ i0 → u0 = i0)
  refine (?_ : _ ↔ ∀ u : ZFSet.{0}, u = u0 → ∀ i : ZFSet.{0}, i = i0 →
      ∀ s : ZFSet.{0}, (∀ z : ZFSet.{0}, z ∈ s ↔ z ∈ u ∧ (z ∈ i → u = i)) →
        p = ZFSet.sUnion s).trans ?_
  · refine forall_congr' fun u => ?_
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_sUnion u w)) (forall_congr' fun i => ?_)
    rw [stdEv_imp, stdEv_all]
    refine imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_sInter i w)) (forall_congr' fun s => ?_)
    rw [stdEv_imp, stdEv_all]
    refine imp_congr (forall_congr' fun z => ?_) ((stdEv_subst2 _ _ _ _).trans (ev_sUnion p s))
    rw [stdEv_iff, stdEv_mem, stdEv_and, stdEv_mem, stdEv_imp, stdEv_mem, stdEv_eq]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      exact h u0 rfl i0 rfl s0 (fun z => ZFSet.mem_sep)
    · intro hp u hu i hi s hs
      subst hu hi
      have hseq : s = s0 := by
        ext z
        rw [hs z, ZFSet.mem_sep]
      rw [hseq, hp]

private lemma ev_prod (p X Y : ZFSet.{0}) :
    stdEv ![p, X, Y] SetTheory.prod.dfn ↔ p = ZFSet.prod X Y := by
  unfold SetTheory.prod.dfn
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ p ↔ ∃ x ∈ X, ∃ y ∈ Y, z = ZFSet.pair x y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_bexsMem]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [stdEv_bexsMem]
    simp only [stdTv_bvar]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    exact (stdEv_subst3 _ _ _ _ _).trans (ev_kpair z x y)
  · simp_rw [← ZFSet.mem_prod]
    exact ⟨fun h => ZFSet.ext h, fun h z => by rw [h]⟩

private lemma ev_succ (y x : ZFSet.{0}) :
    stdEv ![y, x] SetTheory.succ.dfn ↔ y = insert x x := by
  unfold SetTheory.succ.dfn SetTheory.isSucc
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0}, z ∈ y ↔ z = x ∨ z ∈ x).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_or, stdEv_eq, stdEv_mem]
    simp only [stdTv_bvar]
    rfl
  · constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_insert_iff]
    · rintro rfl z
      rw [ZFSet.mem_insert_iff]

private lemma ev_IsInductive (I : ZFSet.{0}) :
    stdEv ![I] SetTheory.IsInductive.dfn ↔ (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) := by
  unfold SetTheory.IsInductive.dfn
  rw [stdEv_and, stdEv_all, stdEv_ballMem]
  simp only [stdTv_bvar]
  refine and_congr ?_ ?_
  · refine (?_ : _ ↔ ∀ e : ZFSet.{0}, e = ∅ → e ∈ I).trans
      ⟨fun h => h ∅ rfl, fun h e he => he.symm ▸ h⟩
    refine forall_congr' fun e => ?_
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst1 _ _ _).trans (ev_isEmpty e)) Iff.rfl
  · refine forall₂_congr fun y _ => ?_
    rw [stdEv_all]
    refine (?_ : _ ↔ ∀ y' : ZFSet.{0}, y' = insert y y → y' ∈ I).trans
      ⟨fun h => h (insert y y) rfl, fun h y' hy' => hy'.symm ▸ h⟩
    refine forall_congr' fun y' => ?_
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst2 _ _ _ _).trans (ev_succ y' y)) Iff.rfl

private lemma dc_isω : DefinesConst SetTheory.isω vnOmega := by
  intro w
  unfold SetTheory.isω
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ x : ZFSet.{0},
      x ∈ w ↔ ∀ I : ZFSet.{0}, (∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I) → x ∈ I).trans ?_
  · refine forall_congr' fun x => ?_
    rw [stdEv_iff, stdEv_mem, stdEv_all]
    simp only [stdTv_bvar]
    refine iff_congr Iff.rfl (forall_congr' fun I => ?_)
    rw [stdEv_imp, stdEv_mem]
    simp only [stdTv_bvar]
    exact imp_congr ((stdEv_subst1 _ _ _).trans (ev_IsInductive I)) Iff.rfl
  · simp_rw [← mem_vnOmega_iff_inductive]
    exact ⟨fun h => ZFSet.ext h, fun h x => by rw [h]⟩

/- `range.dfn`, `function.dfn`, `IsFunction.dfn`, `value.dfn` -/

private def relRange (R : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (ZFSet.sUnion R)).sep (fun y => ∃ x, ZFSet.pair x y ∈ R)

private lemma mem_relRange {R y : ZFSet.{0}} :
    y ∈ relRange R ↔ ∃ x, ZFSet.pair x y ∈ R := by
  unfold relRange
  rw [ZFSet.mem_sep]
  refine ⟨And.right, fun ⟨x, hx⟩ => ⟨?_, x, hx⟩⟩
  rw [ZFSet.mem_sUnion]
  refine ⟨({x, y} : ZFSet.{0}), ?_, by simp⟩
  rw [ZFSet.mem_sUnion]
  exact ⟨ZFSet.pair x y, hx, by simp [ZFSet.pair]⟩

private lemma ev_range (r R : ZFSet.{0}) :
    stdEv ![r, R] SetTheory.range.dfn ↔ r = relRange R := by
  unfold SetTheory.range.dfn
  change stdEv ![r, R] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ y : ZFSet.{0}, y ∈ r ↔ ∃ x, ZFSet.pair x y ∈ R).trans ?_
  · refine forall_congr' fun y => ?_
    rw [stdEv_iff]
    refine iff_congr ?_ ?_
    · exact ev_faf_mem (et_bvar1 y _) (et_bvar3 _ y r _)
    · rw [stdEv_exs]
      refine exists_congr fun x => ?_
      exact ev_faf_mem
        (et_comp2 ev_kpair (et_bvar1 x _) (et_bvar2 x y _))
        (et_bvar5 _ x y r R _)
  · simp_rw [← mem_relRange]
    exact ⟨fun h => ZFSet.ext h, fun h y => by rw [h]⟩

private lemma ev_function (F Y X : ZFSet.{0}) :
    stdEv ![F, Y, X] SetTheory.function.dfn ↔ F = ZFSet.funs X Y := by
  unfold SetTheory.function.dfn
  change stdEv ![F, Y, X] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ f : ZFSet.{0}, f ∈ F ↔ f ∈ ZFSet.funs X Y).trans
    ⟨fun h => ZFSet.ext h, fun h f => by rw [h]⟩
  refine forall_congr' fun f => ?_
  rw [stdEv_iff]
  refine iff_congr (ev_faf_mem (et_bvar1 f _) (et_bvar3 _ f F _)) ?_
  rw [stdEv_and, ZFSet.mem_funs, ZFSet.IsFunc]
  refine and_congr ?_ ?_
  · rw [ev_nest2 SetTheory.isSubsetOf (et_bvar1 f _)
      (et_comp2 ev_prod (et_bvar4 f F Y X _) (et_bvar3 f F Y _)), ev_isSubsetOf]
  · rw [ev_faf_ball (et_bvar4 f F Y X _)]
    refine forall₂_congr fun x _ => ?_
    rw [ev_existsUnique]
    refine existsUnique_congr fun y => ?_
    exact ev_faf_mem
      (et_comp2 ev_kpair (et_bvar2 y x _) (et_bvar1 y _))
      (et_bvar5 _ y x _ f _)

private lemma ev_IsFunction (f : ZFSet.{0}) :
    stdEv ![f] SetTheory.IsFunction.dfn ↔ ∃ X Y : ZFSet.{0}, f ∈ ZFSet.funs X Y := by
  unfold SetTheory.IsFunction.dfn
  change stdEv ![f] (∃¹ ∃¹ _) ↔ _
  rw [stdEv_exs]
  refine exists_congr fun X => ?_
  rw [stdEv_exs]
  refine exists_congr fun Y => ?_
  exact ev_faf_mem (et_bvar3 Y X f _)
    (et_comp2 ev_function (et_bvar2 _ Y _) (et_bvar3 _ Y X _))

private def zfcApp (f x : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (relRange f)).sep (fun z => ∃ y, z ∈ y ∧ ZFSet.pair x y ∈ f)

private lemma ev_value (v f x : ZFSet.{0}) :
    stdEv ![v, f, x] SetTheory.value.dfn ↔ v = zfcApp f x := by
  unfold SetTheory.value.dfn
  change stdEv ![v, f, x] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ z : ZFSet.{0},
      z ∈ v ↔ z ∈ ZFSet.sUnion (relRange f) ∧ ∃ y, z ∈ y ∧ ZFSet.pair x y ∈ f).trans ?_
  · refine forall_congr' fun z => ?_
    rw [stdEv_iff]
    refine iff_congr (ev_faf_mem (et_bvar1 z _) (et_bvar3 _ z v _)) ?_
    rw [stdEv_and]
    refine and_congr ?_ ?_
    · exact ev_faf_mem (et_bvar1 z _)
        (et_comp1 ev_sUnion (et_comp1 ev_range (et_bvar4 _ z v f _)))
    · rw [stdEv_exs]
      refine exists_congr fun y => ?_
      rw [stdEv_and]
      refine and_congr
        (ev_faf_mem (et_bvar2 y z _) (et_bvar2 _ y _))
        (ev_faf_mem (et_comp2 ev_kpair (et_bvar5 y z v f x _) (et_bvar1 y _))
          (et_bvar5 _ y z v f _))
  · unfold zfcApp
    constructor
    · intro h
      ext z
      rw [h z, ZFSet.mem_sep]
    · rintro rfl z
      rw [ZFSet.mem_sep]

private lemma zfcApp_of_mem_funs {X Y f x y : ZFSet.{0}}
    (hf : f ∈ ZFSet.funs X Y) (_hx : x ∈ X) (hpair : ZFSet.pair x y ∈ f) :
    zfcApp f x = y := by
  rw [ZFSet.mem_funs] at hf
  obtain ⟨_, huniq⟩ := hf
  obtain ⟨y0, hy0_mem, hy0_eq⟩ := huniq x _hx
  have hy_eq : y = y0 := hy0_eq y hpair
  subst hy_eq
  ext z
  unfold zfcApp
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, y', hz', hp'⟩
    have rfl' : y' = y := hy0_eq y' hp'
    rwa [← rfl']
  · intro hz
    refine ⟨?_, y, hz, hy0_mem⟩
    rw [ZFSet.mem_sUnion]
    exact ⟨y, mem_relRange.mpr ⟨x, hy0_mem⟩, hz⟩

private lemma zfcApp_mem_codomain {X Y f x : ZFSet.{0}}
    (hf : f ∈ ZFSet.funs X Y) (hx : x ∈ X) :
    zfcApp f x ∈ Y := by
  have hf' := ZFSet.mem_funs.mp hf
  obtain ⟨y, hy, _⟩ := hf'.2 x hx
  rw [zfcApp_of_mem_funs hf hx hy]
  exact (ZFSet.pair_mem_prod.mp (hf'.1 hy)).2

private lemma funs_ext {X Y f1 f2 : ZFSet.{0}}
    (hf1 : f1 ∈ ZFSet.funs X Y) (hf2 : f2 ∈ ZFSet.funs X Y)
    (heq : ∀ x ∈ X, zfcApp f1 x = zfcApp f2 x) : f1 = f2 := by
  obtain ⟨hsub1, huniq1⟩ := ZFSet.mem_funs.mp hf1
  obtain ⟨hsub2, huniq2⟩ := ZFSet.mem_funs.mp hf2
  ext p
  constructor
  · intro hp1
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hsub1 hp1)
    have ha1 := zfcApp_of_mem_funs hf1 hx hp1
    obtain ⟨y2, hy2, _⟩ := huniq2 x hx
    have ha2 := zfcApp_of_mem_funs hf2 hx hy2
    have hy_eq : y = y2 := by rw [← ha1, heq x hx, ha2]
    rwa [hy_eq]
  · intro hp2
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hsub2 hp2)
    have ha2 := zfcApp_of_mem_funs hf2 hx hp2
    obtain ⟨y1, hy1, _⟩ := huniq1 x hx
    have ha1 := zfcApp_of_mem_funs hf1 hx hy1
    have hy_eq : y = y1 := by rw [← ha2, ← heq x hx, ha1]
    rwa [hy_eq]

/- `Constant14` numerals, finite sets, and encoded integers -/

private lemma dc_zero : DefinesConst Constant14.zero ∅ := by
  intro z
  unfold Constant14.zero
  exact (stdEv_subst1 _ _ _).trans (ev_isEmpty z)

private lemma dc_numeral (k : ℕ) : DefinesConst (Constant14.numeral k) (vnNat k) := by
  induction k with
  | zero => exact dc_zero
  | succ k ih =>
    intro y
    unfold Constant14.numeral vnNat
    exact et_comp1 ev_succ ih y

private lemma dc_setPair {Ψ₁ Ψ₂ : SetTheorySemisentence 1} {v₁ v₂ : ZFSet.{0}}
    (h₁ : DefinesConst Ψ₁ v₁) (h₂ : DefinesConst Ψ₂ v₂) :
    DefinesConst (Constant14.setPair Ψ₁ Ψ₂) (ZFSet.pair v₁ v₂) := by
  intro y
  unfold Constant14.setPair
  have h := et_comp2 ev_kpair (h₁ ·) (h₂ ·) y
  rwa [stdEv_e1] at h

private lemma dc_setTriple {Ψ₁ Ψ₂ Ψ₃ : SetTheorySemisentence 1} {v₁ v₂ v₃ : ZFSet.{0}}
    (h₁ : DefinesConst Ψ₁ v₁) (h₂ : DefinesConst Ψ₂ v₂) (h₃ : DefinesConst Ψ₃ v₃) :
    DefinesConst (Constant14.setTriple Ψ₁ Ψ₂ Ψ₃) (ZFSet.pair v₁ (ZFSet.pair v₂ v₃)) :=
  dc_setPair h₁ (dc_setPair h₂ h₃)

private def listToZFSet : List ZFSet.{0} → ZFSet.{0}
  | [] => ∅
  | x :: xs => insert x (listToZFSet xs)

private lemma mem_listToZFSet {z : ZFSet.{0}} {xs : List ZFSet.{0}} :
    z ∈ listToZFSet xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [listToZFSet]
  | cons x xs ih => simp [listToZFSet, ih]

private lemma dc_finiteSet_map {α : Type*} (l : List α)
    (fForm : α → SetTheorySemisentence 1) (fVal : α → ZFSet.{0})
    (hf : ∀ a, DefinesConst (fForm a) (fVal a)) :
    DefinesConst (Constant14.finiteSet (l.map fForm)) (listToZFSet (l.map fVal)) := by
  induction l with
  | nil => exact dc_zero
  | cons a as ih =>
    intro y
    simp only [List.map_cons, Constant14.finiteSet, listToZFSet]
    have h := et_comp2 ev_insert (hf a ·) (ih ·) y
    rwa [stdEv_e1] at h

private noncomputable def intSet : ZFSet.{0} := ZFSet.prod (vnNat 2) vnOmega

private lemma dc_integers : DefinesConst Constant14.integers intSet := by
  intro y
  unfold Constant14.integers intSet
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_prod (et_const0 (dc_numeral 2) _) (et_const0 dc_isω _))

private def encodeInt : ℤ → ZFSet.{0}
  | Int.ofNat k => ZFSet.pair (vnNat 0) (vnNat k)
  | Int.negSucc k => ZFSet.pair (vnNat 1) (vnNat k)

private lemma encodeInt_mem (z : ℤ) : encodeInt z ∈ intSet := by
  unfold intSet
  cases z with
  | ofNat k =>
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem (by decide : 0 < 2), ZFSet.mem_range.mpr ⟨k, rfl⟩⟩
  | negSucc k =>
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem (by decide : 1 < 2), ZFSet.mem_range.mpr ⟨k, rfl⟩⟩

private lemma mem_intSet_iff {w : ZFSet.{0}} :
    w ∈ intSet ↔ ∃ z : ℤ, w = encodeInt z := by
  refine ⟨?_, fun ⟨z, hz⟩ => hz ▸ encodeInt_mem z⟩
  unfold intSet vnOmega
  intro hw
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
  obtain ⟨s, hs, rfl⟩ := mem_vnNat_iff.mp ha
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hb
  interval_cases s
  · exact ⟨Int.ofNat k, rfl⟩
  · exact ⟨Int.negSucc k, rfl⟩

private lemma encodeInt_injective : Function.Injective encodeInt := by
  intro z1 z2 heq
  cases z1 <;> cases z2 <;> simp only [encodeInt, ZFSet.pair_inj] at heq
  · rw [vnNat_injective heq.2]
  · exfalso; exact absurd (vnNat_injective heq.1) (by decide)
  · exfalso; exact absurd (vnNat_injective heq.1) (by decide)
  · rw [vnNat_injective heq.2]

private lemma dc_integerZero : DefinesConst Constant14.integerZero (encodeInt 0) := by
  intro y
  unfold Constant14.integerZero
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _) (et_const0 (dc_numeral 0) _))

private lemma ev_integerSucc_encode (z : ℤ) (w' : ZFSet.{0}) :
    stdEv ![w', encodeInt z] Constant14.integerSucc.dfn ↔ w' = encodeInt (z + 1) := by
  unfold Constant14.integerSucc.dfn
  rw [stdEv_or, stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _),
      ev_faf_notMem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _)]
  simp only [encodeInt_mem z, not_true_eq_false, false_and, or_false, true_and]
  refine (?_ : _ ↔
      ((pi1Val (encodeInt z) = vnNat 0 ∧
          w' = ZFSet.pair (vnNat 0) (insert (pi2Val (encodeInt z)) (pi2Val (encodeInt z)))) ∨
        (pi1Val (encodeInt z) = vnNat 1 ∧
          ((pi2Val (encodeInt z) = vnNat 0 ∧ w' = encodeInt 0) ∨
            ∃ m ∈ vnOmega, pi2Val (encodeInt z) = insert m m ∧
              w' = ZFSet.pair (vnNat 1) m)))).trans ?_
  · rw [stdEv_or, stdEv_and, stdEv_and, stdEv_or, stdEv_and]
    refine or_congr
      (and_congr
        (ev_faf_eq (et_comp1 ev_pi1 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 0) _))
        (ev_faf_eq (et_bvar1 w' _)
          (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _)
            (et_comp1 ev_succ (et_comp1 ev_pi2 (et_bvar3 _ w' (encodeInt z) _))))))
      (and_congr
        (ev_faf_eq (et_comp1 ev_pi1 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 1) _))
        (or_congr
          (and_congr
            (ev_faf_eq (et_comp1 ev_pi2 (et_bvar2 w' (encodeInt z) _)) (et_const0 (dc_numeral 0) _))
            (ev_faf_eq (et_bvar1 w' _) (et_const0 dc_integerZero _)))
          ?_))
    rw [ev_faf_bexs (et_const0 dc_isω _)]
    refine exists_congr fun m => and_congr_right fun _ => ?_
    rw [stdEv_and]
    exact and_congr
      (ev_faf_eq (et_comp1 ev_pi2 (et_bvar4 m vnOmega w' (encodeInt z) _))
        (et_comp1 ev_succ (et_bvar2 _ m _)))
      (ev_faf_eq (et_bvar3 m vnOmega w' _)
        (et_comp2 ev_kpair (et_const0 (dc_numeral 1) _) (et_bvar2 _ m _)))
  · have h01 : vnNat 0 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
    have h10 : vnNat 1 ≠ vnNat 0 := h01.symm
    cases z with
    | ofNat k =>
      simp only [encodeInt, pi1Val_pair, pi2Val_pair, h01, false_and, or_false, true_and]
      rfl
    | negSucc k =>
      simp only [encodeInt, pi1Val_pair, pi2Val_pair, h10, false_and, false_or, true_and]
      cases k with
      | zero =>
        have hno_pred : ¬ ∃ m ∈ vnOmega, vnNat 0 = insert m m ∧ w' = ZFSet.pair (vnNat 1) m := by
          rintro ⟨m, _, hm, _⟩
          have : m ∈ vnNat 0 := hm ▸ ZFSet.mem_insert m m
          exact ZFSet.notMem_empty m this
        simp only [true_and, hno_pred, or_false]
        rfl
      | succ k =>
        have hne0 : vnNat (k + 1) ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by omega)
        simp only [hne0, false_and, false_or]
        constructor
        · rintro ⟨m, hm, hsucc, rfl⟩
          obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hm
          have hr : k + 1 = r + 1 := vnNat_injective hsucc
          have hk : r = k := by omega
          subst hk
          rfl
        · rintro rfl
          exact ⟨vnNat k, ZFSet.mem_range.mpr ⟨k, rfl⟩, rfl, rfl⟩

private lemma ev_integerPred_encode (z : ℤ) (w' : ZFSet.{0}) :
    stdEv ![w', encodeInt z] Constant14.integerPred.dfn ↔ w' = encodeInt (z - 1) := by
  unfold Constant14.integerPred.dfn
  rw [stdEv_or, stdEv_and, stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _),
      ev_faf_mem (et_bvar1 w' _) (et_const0 dc_integers _),
      ev_nest2 Constant14.integerSucc.dfn (et_bvar2 w' (encodeInt z) _) (et_bvar1 w' _),
      ev_faf_notMem (et_bvar2 w' (encodeInt z) _) (et_const0 dc_integers _)]
  simp only [encodeInt_mem z, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw', hsucc⟩
    obtain ⟨u, rfl⟩ := mem_intSet_iff.mp hw'
    rw [ev_integerSucc_encode u (encodeInt z)] at hsucc
    have hzu : z = u + 1 := encodeInt_injective hsucc
    have hu : u = z - 1 := by omega
    rw [hu]
  · rintro rfl
    refine ⟨encodeInt_mem (z - 1), ?_⟩
    rw [ev_integerSucc_encode (z - 1) (encodeInt z)]
    congr 1
    omega

/- ## Section 4: Instruction Table, Configurations, `nextStep`, `orbit`, and `halts` -/

private noncomputable def cfgSetVal (N : ℕ) : ZFSet.{0} :=
  ZFSet.prod (vnNat N) (ZFSet.prod intSet (ZFSet.funs intSet (vnNat 2)))

private lemma dc_configSet (N : ℕ) : DefinesConst (Constant14.configSet N) (cfgSetVal N) := by
  intro y
  unfold Constant14.configSet cfgSetVal
  exact ev_faf_eq (et_bvar1 y _)
    (et_comp2 ev_prod (et_const0 (dc_numeral N) _)
      (et_comp2 ev_prod (et_const0 dc_integers _)
        (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _))))

private lemma mem_cfgSetVal_iff {N : ℕ} {z : ZFSet.{0}} :
    z ∈ cfgSetVal N ↔
      ∃ (qCode : ℕ) (pos : ℤ) (g : ZFSet.{0}),
        qCode < N ∧ g ∈ ZFSet.funs intSet (vnNat 2) ∧
          z = ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g) := by
  unfold cfgSetVal
  constructor
  · intro hz
    obtain ⟨s, hs, p, hp, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨qCode, hq, rfl⟩ := mem_vnNat_iff.mp hs
    obtain ⟨w, hw, g, hg, rfl⟩ := ZFSet.mem_prod.mp hp
    obtain ⟨pos, rfl⟩ := mem_intSet_iff.mp hw
    exact ⟨qCode, pos, g, hq, hg, rfl⟩
  · rintro ⟨qCode, pos, g, hq, hg, rfl⟩
    exact ZFSet.pair_mem_prod.mpr
      ⟨vnNat_lt_mem hq, ZFSet.pair_mem_prod.mpr ⟨encodeInt_mem pos, hg⟩⟩

private def entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) : SetTheorySemisentence 1 :=
  Constant14.transitionEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private def entryVal (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ZFSet.{0} :=
  ZFSet.pair (ZFSet.pair (vnNat t.1) (vnNat t.2.1))
    (ZFSet.pair (vnNat t.2.2.1) (ZFSet.pair (vnNat t.2.2.2.1) (vnNat t.2.2.2.2)))

private lemma dc_entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    DefinesConst (entryForm t) (entryVal t) := by
  unfold entryForm Constant14.transitionEntry entryVal
  exact dc_setPair (dc_setPair (dc_numeral _) (dc_numeral _))
    (dc_setTriple (dc_numeral _) (dc_numeral _) (dc_numeral _))

private def transTuples {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let o := Constant14.transitionCode M q sym
      (q.val, sym.val, o.1, o.2.1, o.2.2)).flatten ++
  List.ofFn fun sym : Fin 2 =>
    (n, sym.val, n, sym.val, Constant14.directionCode none)

private def instrTableVal {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ZFSet.{0} :=
  listToZFSet ((transTuples M).map entryVal)

private lemma dc_instructionTable {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst (Constant14.instructionTable M) (instrTableVal M) := by
  unfold Constant14.instructionTable instrTableVal
  have hmap : (transTuples M).map entryForm = Constant14.transitionEntries M := by
    simp [transTuples, Constant14.transitionEntries, entryForm, List.map_flatten,
      List.map_ofFn, Function.comp_def]
  rw [← hmap]
  exact dc_finiteSet_map (transTuples M) entryForm entryVal dc_entryForm

private def transLookup {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode symCode : ℕ) : ℕ × ℕ × ℕ :=
  if hq : qCode < n then
    if hs : symCode < 2 then
      Constant14.transitionCode M ⟨qCode, hq⟩ ⟨symCode, hs⟩
    else (n, 0, 1)
  else (n, symCode, 1)

private lemma transitionCode_bounds {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (q : Fin n) (sym : Fin 2) :
    let o := Constant14.transitionCode M q sym
    o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
  dsimp only [Constant14.transitionCode]
  cases M q sym with
  | none =>
    dsimp only [Constant14.directionCode]
    exact ⟨Nat.lt_succ_self n, sym.isLt, by decide⟩
  | some p =>
    rcases p with ⟨q', ⟨sym', d⟩⟩
    dsimp only
    refine ⟨?_, sym'.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some qv => exact Nat.lt_succ_of_lt qv.isLt
    · cases d <;> decide

private lemma instrTableVal_funs_and_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    instrTableVal M ∈ ZFSet.funs
        (ZFSet.prod (vnNat (n + 1)) (vnNat 2))
        (ZFSet.prod (vnNat (n + 1)) (ZFSet.prod (vnNat 2) (vnNat 3))) ∧
      ∀ (qCode symCode : ℕ), qCode < n + 1 → symCode < 2 →
        zfcApp (instrTableVal M) (ZFSet.pair (vnNat qCode) (vnNat symCode)) =
          let o := transLookup M qCode symCode
          ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)) := by
  have hmem_iff : ∀ p : ZFSet.{0}, p ∈ instrTableVal M ↔
      (∃ (q : Fin n) (sym : Fin 2),
        let o := Constant14.transitionCode M q sym
        p = entryVal (q.val, sym.val, o.1, o.2.1, o.2.2)) ∨
      (∃ sym : Fin 2, p = entryVal (n, sym.val, n, sym.val, 1)) := by
    intro p
    unfold instrTableVal
    rw [mem_listToZFSet, List.mem_map]
    simp only [transTuples, List.mem_append, List.mem_flatten, List.mem_ofFn,
      Constant14.directionCode]
    constructor
    · rintro ⟨t, (⟨l, ⟨q, rfl⟩, ht⟩ | ⟨sym, rfl⟩), rfl⟩
      · obtain ⟨sym, rfl⟩ := List.mem_ofFn.mp ht
        exact Or.inl ⟨q, sym, rfl⟩
      · exact Or.inr ⟨sym, rfl⟩
    · rintro (⟨q, sym, rfl⟩ | ⟨sym, rfl⟩)
      · refine ⟨_, Or.inl ⟨_, ⟨q, rfl⟩, List.mem_ofFn.mpr ⟨sym, rfl⟩⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨sym, rfl⟩, rfl⟩
  have hfuns : instrTableVal M ∈ ZFSet.funs
      (ZFSet.prod (vnNat (n + 1)) (vnNat 2))
      (ZFSet.prod (vnNat (n + 1)) (ZFSet.prod (vnNat 2) (vnNat 3))) := by
    rw [ZFSet.mem_funs, ZFSet.IsFunc]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases (hmem_iff p).mp hp with ⟨q, sym, rfl⟩ | ⟨sym, rfl⟩
      · obtain ⟨hb1, hb2, hb3⟩ := transitionCode_bounds M q sym
        exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_of_lt q.isLt), vnNat_lt_mem sym.isLt⟩,
           ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hb1,
             ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hb2, vnNat_lt_mem hb3⟩⟩⟩
      · exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_self n), vnNat_lt_mem sym.isLt⟩,
           ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem (Nat.lt_succ_self n),
             ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem sym.isLt, vnNat_lt_mem (by decide : 1 < 3)⟩⟩⟩
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hx
      obtain ⟨qCode, hq, rfl⟩ := mem_vnNat_iff.mp ha
      obtain ⟨symCode, hs, rfl⟩ := mem_vnNat_iff.mp hb
      let o := transLookup M qCode symCode
      refine ⟨ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)), ?_, ?_⟩
      · dsimp only
        rw [hmem_iff]
        by_cases hqn : qCode < n
        · left
          refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
          dsimp only [o, transLookup]; rw [dif_pos hqn, dif_pos hs]; rfl
        · have hqe : qCode = n := by omega
          subst qCode
          right
          refine ⟨⟨symCode, hs⟩, ?_⟩
          dsimp only [o, transLookup]; rw [dif_neg (Nat.lt_irrefl n)]; rfl
      · intro y hy
        rcases (hmem_iff _).mp hy with ⟨q, sym, heq⟩ | ⟨sym, heq⟩
        · obtain ⟨h1, rfl⟩ := ZFSet.pair_injective heq
          obtain ⟨hq1, hs1⟩ := ZFSet.pair_injective h1
          have hqc : qCode = q.val := vnNat_injective hq1
          have hsc : symCode = sym.val := vnNat_injective hs1
          subst qCode symCode
          dsimp only [o, transLookup]
          rw [dif_pos q.isLt, dif_pos sym.isLt]
        · obtain ⟨h1, rfl⟩ := ZFSet.pair_injective heq
          obtain ⟨hq1, hs1⟩ := ZFSet.pair_injective h1
          have hqc : qCode = n := vnNat_injective hq1
          have hsc : symCode = sym.val := vnNat_injective hs1
          subst qCode symCode
          dsimp only [o, transLookup]
          rw [dif_neg (Nat.lt_irrefl n)]
  refine ⟨hfuns, fun qCode symCode hq hs => ?_⟩
  have hx : ZFSet.pair (vnNat qCode) (vnNat symCode) ∈ ZFSet.prod (vnNat (n + 1)) (vnNat 2) :=
    ZFSet.pair_mem_prod.mpr ⟨vnNat_lt_mem hq, vnNat_lt_mem hs⟩
  let o := transLookup M qCode symCode
  have hmem_pair : ZFSet.pair (ZFSet.pair (vnNat qCode) (vnNat symCode))
      (ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2))) ∈ instrTableVal M := by
    rw [hmem_iff]
    by_cases hqn : qCode < n
    · left; refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]; rw [dif_pos hqn, dif_pos hs]; rfl
    · have hqe : qCode = n := by omega
      subst qCode
      right; refine ⟨⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]; rw [dif_neg (Nat.lt_irrefl n)]; rfl
  exact zfcApp_of_mem_funs hfuns hx hmem_pair

/- ZFC-level one-step configuration function `zfcStepFn` -/

private noncomputable def zfcUpdateTape (g posSet valSet : ZFSet.{0}) : ZFSet.{0} :=
  letI : ZFSet.Definable₁ (fun w => if w = posSet then valSet else zfcApp g w) :=
    Classical.allZFSetDefinable _
  ZFSet.map (fun w => if w = posSet then valSet else zfcApp g w) intSet

private lemma zfcUpdateTape_mem_funs {g posSet valSet : ZFSet.{0}}
    (hg : g ∈ ZFSet.funs intSet (vnNat 2)) (hval : valSet ∈ vnNat 2) :
    zfcUpdateTape g posSet valSet ∈ ZFSet.funs intSet (vnNat 2) := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => if w = posSet then valSet else zfcApp g w
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  change ZFSet.map fn intSet ∈ ZFSet.funs intSet (vnNat 2)
  rw [ZFSet.mem_funs, ZFSet.map_isFunc]
  intro w hw
  dsimp [fn]
  split_ifs
  · exact hval
  · exact zfcApp_mem_codomain hg hw

private lemma zfcUpdateTape_app {g posSet valSet w : ZFSet.{0}}
    (hg : g ∈ ZFSet.funs intSet (vnNat 2)) (hval : valSet ∈ vnNat 2) (hw : w ∈ intSet) :
    zfcApp (zfcUpdateTape g posSet valSet) w =
      if w = posSet then valSet else zfcApp g w := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun u => if u = posSet then valSet else zfcApp g u
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  have hfuns : zfcUpdateTape g posSet valSet ∈ ZFSet.funs intSet (vnNat 2) :=
    zfcUpdateTape_mem_funs hg hval
  have hmem : ZFSet.pair w (fn w) ∈ zfcUpdateTape g posSet valSet := by
    change ZFSet.pair w (fn w) ∈ ZFSet.map fn intSet
    exact ZFSet.mem_map.mpr ⟨w, hw, rfl⟩
  exact zfcApp_of_mem_funs hfuns hw hmem

private noncomputable def decodePos (w : ZFSet.{0}) : ℤ :=
  if hw : w ∈ intSet then Classical.choose (mem_intSet_iff.mp hw) else 0

private lemma decodePos_encodeInt (p : ℤ) : decodePos (encodeInt p) = p := by
  unfold decodePos
  rw [dif_pos (encodeInt_mem p)]
  exact encodeInt_injective (Classical.choose_spec (mem_intSet_iff.mp (encodeInt_mem p))).symm

private noncomputable def zfcStepFn {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (z : ZFSet.{0}) : ZFSet.{0} :=
  if z ∈ cfgSetVal (n + 1) then
    let qSet := pi1Val z
    let posSet := pi1Val (pi2Val z)
    let g := pi2Val (pi2Val z)
    let symSet := zfcApp g posSet
    let t := zfcApp (instrTableVal M) (ZFSet.pair qSet symSet)
    let qNext := pi1Val t
    let wrSet := pi1Val (pi2Val t)
    let dirSet := pi2Val (pi2Val t)
    let posVal := decodePos posSet
    let posNext : ZFSet.{0} :=
      if dirSet = vnNat 0 then encodeInt (posVal - 1)
      else if dirSet = vnNat 1 then encodeInt posVal
      else encodeInt (posVal + 1)
    let gNext := zfcUpdateTape g posSet wrSet
    ZFSet.pair qNext (ZFSet.pair posNext gNext)
  else ∅

private lemma zfcStepFn_of_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (pos : ℤ) (g : ZFSet.{0})
    (hq : qCode < n + 1) (hg : g ∈ ZFSet.funs intSet (vnNat 2))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcApp g (encodeInt pos) = vnNat symCode) :
    let o := transLookup M qCode symCode
    let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
    zfcStepFn M (ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)) =
      ZFSet.pair (vnNat o.1)
        (ZFSet.pair (encodeInt pos') (zfcUpdateTape g (encodeInt pos) (vnNat o.2.1))) := by
  let z := ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)
  have hz : z ∈ cfgSetVal (n + 1) := mem_cfgSetVal_iff.mpr ⟨qCode, pos, g, hq, hg, rfl⟩
  unfold zfcStepFn
  rw [if_pos hz]
  dsimp only
  have hp1 : pi1Val z = vnNat qCode := pi1Val_pair _ _
  have hp2 : pi2Val z = ZFSet.pair (encodeInt pos) g := pi2Val_pair _ _
  have hpos : pi1Val (pi2Val z) = encodeInt pos := by rw [hp2, pi1Val_pair]
  have hgv : pi2Val (pi2Val z) = g := by rw [hp2, pi2Val_pair]
  obtain ⟨_, happ⟩ := instrTableVal_funs_and_app M
  let o := transLookup M qCode symCode
  have ht : zfcApp (instrTableVal M)
      (ZFSet.pair (pi1Val z) (zfcApp (pi2Val (pi2Val z)) (pi1Val (pi2Val z)))) =
      ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2)) := by
    rw [hp1, hgv, hpos, hsym]
    exact happ qCode symCode hq hs
  rw [ht, pi1Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, hpos, hgv, decodePos_encodeInt]
  congr 1; congr 1
  have hd0 : (vnNat o.2.2 = vnNat 0) ↔ (o.2.2 = 0) := vnNat_injective.eq_iff
  have hd1 : (vnNat o.2.2 = vnNat 1) ↔ (o.2.2 = 1) := vnNat_injective.eq_iff
  simp only [hd0, hd1]
  dsimp only [o]
  split_ifs <;> rfl

private lemma zfcStepFn_mem_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    {z : ZFSet.{0}} (hz : z ∈ cfgSetVal (n + 1)) :
    zfcStepFn M z ∈ cfgSetVal (n + 1) := by
  obtain ⟨qCode, pos, g, hq, hg, rfl⟩ := mem_cfgSetVal_iff.mp hz
  have hsym_mem : zfcApp g (encodeInt pos) ∈ vnNat 2 :=
    zfcApp_mem_codomain hg (encodeInt_mem pos)
  obtain ⟨symCode, hs, hsym⟩ := mem_vnNat_iff.mp hsym_mem
  rw [zfcStepFn_of_cfg M qCode pos g hq hg symCode hs hsym]
  let o := transLookup M qCode symCode
  have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
    dsimp only [o, transLookup]
    by_cases hqn : qCode < n
    · rw [dif_pos hqn, dif_pos hs]
      exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
    · rw [dif_neg hqn]
      dsimp only
      exact ⟨Nat.lt_succ_self n, hs, by decide⟩
  exact mem_cfgSetVal_iff.mpr
    ⟨o.1, if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1,
     zfcUpdateTape g (encodeInt pos) (vnNat o.2.1),
     hob.1, zfcUpdateTape_mem_funs hg (vnNat_lt_mem hob.2.1), rfl⟩

private lemma ev_nextConfig_iff {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (z' z : ZFSet.{0}) :
    stdEv ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) ↔
      z ∈ cfgSetVal (n + 1) ∧ z' = zfcStepFn M z := by
  unfold Constant14.nextConfig
  rw [stdEv_and, stdEv_and]
  rw [ev_faf_mem (et_bvar2 z' z _) (et_const0 (dc_configSet (n + 1)) _),
      ev_faf_mem (et_bvar1 z' _) (et_const0 (dc_configSet (n + 1)) _)]
  by_cases hz : z ∈ cfgSetVal (n + 1)
  · simp only [hz, true_and]
    obtain ⟨qCode, pos, g, hq, hg, rfl⟩ := mem_cfgSetVal_iff.mp hz
    let z0 := ZFSet.pair (vnNat qCode) (ZFSet.pair (encodeInt pos) g)
    have hsym_mem : zfcApp g (encodeInt pos) ∈ vnNat 2 :=
      zfcApp_mem_codomain hg (encodeInt_mem pos)
    obtain ⟨symCode, hs, hsym⟩ := mem_vnNat_iff.mp hsym_mem
    let o := transLookup M qCode symCode
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hs]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
      · rw [dif_neg hqn]
        dsimp only
        exact ⟨Nat.lt_succ_self n, hs, by decide⟩
    let tVal := ZFSet.pair (vnNat o.1) (ZFSet.pair (vnNat o.2.1) (vnNat o.2.2))
    let pos' : ℤ := if o.2.2 = 0 then pos - 1 else if o.2.2 = 1 then pos else pos + 1
    have hstep_val := zfcStepFn_of_cfg M qCode pos g hq hg symCode hs hsym
    change zfcStepFn M z0 = ZFSet.pair (vnNat o.1)
      (ZFSet.pair (encodeInt pos') (zfcUpdateTape g (encodeInt pos) (vnNat o.2.1))) at hstep_val
    obtain ⟨_, happ⟩ := instrTableVal_funs_and_app M
    have htVal_eq : zfcApp (instrTableVal M)
        (ZFSet.pair (pi1Val z0) (zfcApp (pi2Val (pi2Val z0)) (pi1Val (pi2Val z0)))) = tVal := by
      dsimp [z0, tVal]
      rw [pi1Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, hsym]
      exact happ qCode symCode hq hs
    rw [stdEv_exs]
    refine (and_congr Iff.rfl (exists_congr fun t => (?_ : _ ↔
        (t = tVal ∧
         pi1Val z' = pi1Val t ∧
         ((pi2Val (pi2Val t) = vnNat 0 ∧
             stdEv ![pi1Val (pi2Val z'), pi1Val (pi2Val z0)] Constant14.integerPred.dfn) ∨
           (pi2Val (pi2Val t) = vnNat 1 ∧ pi1Val (pi2Val z') = pi1Val (pi2Val z0)) ∨
           (pi2Val (pi2Val t) = vnNat 2 ∧
             stdEv ![pi1Val (pi2Val z'), pi1Val (pi2Val z0)] Constant14.integerSucc.dfn)) ∧
         zfcApp (pi2Val (pi2Val z')) (pi1Val (pi2Val z0)) = pi1Val (pi2Val t) ∧
         ∀ k ∈ intSet, k ≠ pi1Val (pi2Val z0) →
           zfcApp (pi2Val (pi2Val z')) k = zfcApp (pi2Val (pi2Val z0)) k)))).trans ?_
    · rw [stdEv_and, stdEv_and, stdEv_and, stdEv_and]
      refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
      · rw [ev_faf_eq (et_bvar1 t _)
          (et_comp2 ev_value (et_const0 (dc_instructionTable M) _)
            (et_comp2 ev_kpair
              (et_comp1 ev_pi1 (et_bvar4 _ t z' z0 _))
              (et_comp2 ev_value
                (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))))),
          htVal_eq]
      · exact ev_faf_eq
          (et_comp1 ev_pi1 (et_bvar2 t z' _))
          (et_comp1 ev_pi1 (et_bvar2 _ t _))
      · rw [stdEv_or, stdEv_or, stdEv_and, stdEv_and, stdEv_and]
        refine or_congr
          (and_congr
            (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
              (et_const0 (dc_numeral 0) _))
            (ev_nest2 Constant14.integerPred.dfn
              (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
              (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _)))))
          (or_congr
            (and_congr
              (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
                (et_const0 (dc_numeral 1) _))
              (ev_faf_eq
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar4 _ t z' z0 _)))))
            (and_congr
              (ev_faf_eq (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar1 t _)))
                (et_const0 (dc_numeral 2) _))
              (ev_nest2 Constant14.integerSucc.dfn
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
                (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _))))))
      · exact ev_faf_eq
          (et_comp2 ev_value
            (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar2 t z' _)))
            (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar3 t z' z0 _))))
          (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar2 _ t _)))
      · rw [ev_faf_ball (et_const0 dc_integers _)]
        refine forall₂_congr fun k _ => ?_
        rw [stdEv_imp]
        exact imp_congr
          (ev_faf_ne (et_bvar1 k _)
            (et_comp1 ev_pi1 (et_comp1 ev_pi2 (et_bvar6 _ k intSet t z' z0 _))))
          (ev_faf_eq
            (et_comp2 ev_value
              (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar4 k intSet t z' _)))
              (et_bvar1 k _))
            (et_comp2 ev_value
              (et_comp1 ev_pi2 (et_comp1 ev_pi2 (et_bvar6 _ k intSet t z' z0 _)))
              (et_bvar2 _ k _)))
    · constructor
      · rintro ⟨hz', t, rfl, hq_eq, hdir, hwr, hrest⟩
        obtain ⟨q2, pos2, g2, _, hg2, rfl⟩ := mem_cfgSetVal_iff.mp hz'
        dsimp [z0, tVal] at hq_eq hdir hwr hrest
        rw [pi1Val_pair, pi1Val_pair] at hq_eq
        rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair] at hdir
        rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair] at hwr
        simp only [pi2Val_pair, pi1Val_pair] at hrest
        rw [hstep_val, hq_eq]
        congr 1; congr 1
        · have hd2 := hob.2.2
          interval_cases hdv : o.2.2
          · have h01 : vnNat 0 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
            have h02 : vnNat 0 ≠ vnNat 2 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h01, h02, false_and, or_false] at hdir
            rw [ev_integerPred_encode] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
          · have h10 : vnNat 1 ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by decide)
            have h12 : vnNat 1 ≠ vnNat 2 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h10, h12, false_and, false_or, or_false] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
          · have h20 : vnNat 2 ≠ vnNat 0 := fun h => absurd (vnNat_injective h) (by decide)
            have h21 : vnNat 2 ≠ vnNat 1 := fun h => absurd (vnNat_injective h) (by decide)
            simp only [true_and, h20, h21, false_and, false_or] at hdir
            rw [ev_integerSucc_encode] at hdir
            dsimp [pos']; rw [hdv]; simpa using hdir
        · refine funs_ext hg2 (zfcUpdateTape_mem_funs hg (vnNat_lt_mem hob.2.1)) fun k hk => ?_
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) hk]
          by_cases hkp : k = encodeInt pos
          · rw [if_pos hkp, hkp, hwr]
          · rw [if_neg hkp, hrest k hk hkp]
      · rintro rfl
        refine ⟨zfcStepFn_mem_cfg M hz, tVal, rfl, ?_, ?_, ?_, ?_⟩
        · rw [hstep_val]; dsimp [tVal]; rw [pi1Val_pair, pi1Val_pair]
        · rw [hstep_val]; dsimp [z0, tVal]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair]
          have hd2 := hob.2.2
          interval_cases hdv : o.2.2
          · left; refine ⟨rfl, ?_⟩
            rw [ev_integerPred_encode]; dsimp [pos']; rw [hdv]; rfl
          · right; left; refine ⟨rfl, ?_⟩
            dsimp [pos']; rw [hdv]; rfl
          · right; right; refine ⟨rfl, ?_⟩
            rw [ev_integerSucc_encode]; dsimp [pos']; rw [hdv]; rfl
        · rw [hstep_val]; dsimp [z0, tVal]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi1Val_pair, pi2Val_pair, pi1Val_pair]
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) (encodeInt_mem pos), if_pos rfl]
        · intro k hk hne
          dsimp [z0] at hne
          rw [pi2Val_pair, pi1Val_pair] at hne
          rw [hstep_val]; dsimp [z0]
          rw [pi2Val_pair, pi2Val_pair, pi2Val_pair, pi2Val_pair]
          rw [zfcUpdateTape_app hg (vnNat_lt_mem hob.2.1) hk, if_neg hne]
  · simp [hz]

private noncomputable def nextStepVal {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ZFSet.{0} :=
  letI : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))

private lemma nextStepVal_funs_and_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    nextStepVal M ∈ ZFSet.funs (cfgSetVal (n + 1)) (cfgSetVal (n + 1)) ∧
      ∀ z ∈ cfgSetVal (n + 1), zfcApp (nextStepVal M) z = zfcStepFn M z := by
  let _ : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  have hfuns : nextStepVal M ∈ ZFSet.funs (cfgSetVal (n + 1)) (cfgSetVal (n + 1)) := by
    change ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1)) ∈ _
    rw [ZFSet.mem_funs, ZFSet.map_isFunc]
    exact fun _ hz => zfcStepFn_mem_cfg M hz
  refine ⟨hfuns, fun z hz => ?_⟩
  have hmem : ZFSet.pair z (zfcStepFn M z) ∈ nextStepVal M := by
    change ZFSet.pair z (zfcStepFn M z) ∈ ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))
    exact ZFSet.mem_map.mpr ⟨z, hz, rfl⟩
  exact zfcApp_of_mem_funs hfuns hz hmem

private lemma dc_nextStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) (nextStepVal M) := by
  let _ : ZFSet.Definable₁ (zfcStepFn M) := Classical.allZFSetDefinable _
  intro p
  unfold Constant14.nextStep
  change stdEv ![p] (∀¹ _) ↔ _
  rw [stdEv_all]
  refine (?_ : _ ↔ ∀ e : ZFSet.{0}, e ∈ p ↔ e ∈ nextStepVal M).trans
    ⟨fun h => ZFSet.ext h, fun h e => by rw [h]⟩
  refine forall_congr' fun e => ?_
  rw [stdEv_iff]
  refine iff_congr (ev_faf_mem (et_bvar1 e _) (et_bvar3 _ e p _)) ?_
  rw [ev_faf_bexs (et_const0 (dc_configSet (n + 1)) _)]
  refine (?_ : _ ↔ ∃ z ∈ cfgSetVal (n + 1),
      ∃ z' ∈ cfgSetVal (n + 1), e = ZFSet.pair z z' ∧ z' = zfcStepFn M z).trans ?_
  · refine exists_congr fun z => and_congr_right fun hz => ?_
    rw [ev_faf_bexs (et_const0 (dc_configSet (n + 1)) _)]
    refine exists_congr fun z' => and_congr_right fun _ => ?_
    rw [stdEv_and]
    rw [ev_faf_eq (et_bvar5 z' _ z _ e _)
          (et_comp2 ev_kpair (et_bvar4 _ z' _ z _) (et_bvar2 _ z' _)),
        ev_nest2 (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))
          (et_bvar1 z' _) (et_bvar3 z' _ z _),
        ev_nextConfig_iff M z' z]
    exact and_congr Iff.rfl ⟨And.right, fun h => ⟨hz, h⟩⟩
  · change _ ↔ e ∈ ZFSet.map (zfcStepFn M) (cfgSetVal (n + 1))
    rw [ZFSet.mem_map]
    constructor
    · rintro ⟨z, hz, z', _, rfl, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, zfcStepFn M z, zfcStepFn_mem_cfg M hz, rfl, rfl⟩

/- ## Section 5: Encoded Lean Configurations, `orbit`, and Final Contradiction -/

private noncomputable def encodeTape (T : Tape (Fin 2)) (pos : ℤ) : ZFSet.{0} :=
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => vnNat (T.nth (decodePos w - pos)).val
  letI : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  ZFSet.map fn intSet

private lemma encodeTape_funs_and_app (T : Tape (Fin 2)) (pos : ℤ) :
    encodeTape T pos ∈ ZFSet.funs intSet (vnNat 2) ∧
      ∀ m : ℤ, zfcApp (encodeTape T pos) (encodeInt m) = vnNat (T.nth (m - pos)).val := by
  let fn : ZFSet.{0} → ZFSet.{0} := fun w => vnNat (T.nth (decodePos w - pos)).val
  let _ : ZFSet.Definable₁ fn := Classical.allZFSetDefinable _
  have hfn_eq (m : ℤ) : fn (encodeInt m) = vnNat (T.nth (m - pos)).val := by
    dsimp [fn]
    rw [decodePos_encodeInt]
  have hfuns : encodeTape T pos ∈ ZFSet.funs intSet (vnNat 2) := by
    change ZFSet.map fn intSet ∈ ZFSet.funs intSet (vnNat 2)
    rw [ZFSet.mem_funs, ZFSet.map_isFunc]
    intro w hw
    obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
    rw [hfn_eq m]
    exact vnNat_lt_mem (T.nth (m - pos)).isLt
  refine ⟨hfuns, fun m => ?_⟩
  have hmem : ZFSet.pair (encodeInt m) (fn (encodeInt m)) ∈ encodeTape T pos := by
    change ZFSet.pair (encodeInt m) (fn (encodeInt m)) ∈ ZFSet.map fn intSet
    exact ZFSet.mem_map.mpr ⟨encodeInt m, encodeInt_mem m, rfl⟩
  rw [zfcApp_of_mem_funs hfuns (encodeInt_mem m) hmem, hfn_eq m]

private lemma blank_tape_nth (i : ℤ) : (Tape.mk₁ ([] : List (Fin 2))).nth i = 0 := by
  cases i with
  | ofNat k =>
    cases k <;> simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]
  | negSucc k =>
    simp [Tape.mk₁, Tape.mk₂, Tape.nth, Tape.mk', Fin.default_eq_zero]

private lemma dc_emptyTape :
    DefinesConst Constant14.emptyTape (encodeTape (Tape.mk₁ []) 0) := by
  intro f
  unfold Constant14.emptyTape
  rw [stdEv_and]
  rw [ev_faf_mem (et_bvar1 f _)
        (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _)),
      ev_faf_ball (et_const0 dc_integers _)]
  refine (and_congr Iff.rfl (forall₂_congr fun i _ =>
      (?_ : _ ↔ zfcApp f i = vnNat 0))).trans ?_
  · exact ev_faf_eq
      (et_comp2 ev_value (et_bvar3 i intSet f _) (et_bvar1 i _))
      (et_const0 (dc_numeral 0) _)
  · obtain ⟨he_funs, he_app⟩ := encodeTape_funs_and_app (Tape.mk₁ []) 0
    constructor
    · rintro ⟨hf, hall⟩
      refine funs_ext hf he_funs fun w hw => ?_
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [hall (encodeInt m) hw, he_app m, blank_tape_nth]
      rfl
    · rintro rfl
      refine ⟨he_funs, fun w hw => ?_⟩
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [he_app m, blank_tape_nth]
      rfl

private abbrev ExtCfg (n : ℕ) := Option (Fin n) × ℤ × Tape (Fin 2)

private def extInit (n : ℕ) [NeZero n] : ExtCfg n :=
  (some 0, 0, Tape.mk₁ [])

private def extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ExtCfg n → ExtCfg n
  | (none, pos, T) => (none, pos, T)
  | (some q, pos, T) =>
    match M q T.head with
    | none => (none, pos, T)
    | some (q', Stmt.write sym d) =>
      let pos' := match d with
        | Dir.left => pos - 1
        | Dir.right => pos + 1
      (q', pos', (T.write sym).move d)

private noncomputable def encodeExtCfg {n : ℕ} (c : ExtCfg n) : ZFSet.{0} :=
  ZFSet.pair (vnNat (Constant14.stateCode c.1))
    (ZFSet.pair (encodeInt c.2.1) (encodeTape c.2.2 c.2.1))

private lemma encodeExtCfg_mem {n : ℕ} (c : ExtCfg n) :
    encodeExtCfg c ∈ cfgSetVal (n + 1) := by
  refine mem_cfgSetVal_iff.mpr ⟨Constant14.stateCode c.1, c.2.1, encodeTape c.2.2 c.2.1, ?_,
    (encodeTape_funs_and_app c.2.2 c.2.1).1, rfl⟩
  cases c.1 with
  | none => exact Nat.lt_succ_self n
  | some q => exact Nat.lt_succ_of_lt q.isLt

private lemma dc_initialConfig (n : ℕ) [NeZero n] :
    DefinesConst Constant14.initialConfig (encodeExtCfg (extInit n)) := by
  intro z
  unfold Constant14.initialConfig
  rw [ev_faf_eq (et_bvar1 z _)
    (et_comp2 ev_kpair (et_const0 (dc_numeral 0) _)
      (et_comp2 ev_kpair (et_const0 dc_integerZero _) (et_const0 dc_emptyTape _)))]
  rfl

private lemma zfcStepFn_encodeExtCfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (c : ExtCfg n) :
    zfcStepFn M (encodeExtCfg c) = encodeExtCfg (extStep M c) := by
  rcases c with ⟨qOpt, pos, T⟩
  obtain ⟨hg, happ⟩ := encodeTape_funs_and_app T pos
  have hsym : zfcApp (encodeTape T pos) (encodeInt pos) = vnNat T.head.val := by
    have h := happ pos
    rw [sub_self] at h
    exact h
  cases qOpt with
  | none =>
    have hstep := zfcStepFn_of_cfg M n pos (encodeTape T pos) (Nat.lt_succ_self n) hg
      T.head.val T.head.isLt hsym
    dsimp only [encodeExtCfg, Constant14.stateCode] at hstep
    dsimp only [encodeExtCfg, extStep, Constant14.stateCode]
    rw [hstep]
    have hlu : transLookup M n T.head.val = (n, T.head.val, 1) := by
      unfold transLookup; rw [dif_neg (Nat.lt_irrefl n)]
    rw [hlu]
    have h10 : (1 : ℕ) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    congr 1; congr 1
    refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem T.head.isLt)) hg fun w hw => ?_
    obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
    rw [zfcUpdateTape_app hg (vnNat_lt_mem T.head.isLt) hw]
    by_cases hmp : m = pos
    · subst hmp
      rw [if_pos rfl, happ m, sub_self]; rfl
    · have hne : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
      rw [if_neg hne]
  | some q =>
    have hstep := zfcStepFn_of_cfg M q.val pos (encodeTape T pos) (Nat.lt_succ_of_lt q.isLt) hg
      T.head.val T.head.isLt hsym
    dsimp only [encodeExtCfg, Constant14.stateCode] at hstep
    change zfcStepFn M (ZFSet.pair (vnNat q.val) (ZFSet.pair (encodeInt pos) (encodeTape T pos))) =
      encodeExtCfg (extStep M (some q, pos, T))
    rw [hstep]
    have hlu : transLookup M q.val T.head.val = Constant14.transitionCode M q T.head := by
      unfold transLookup
      rw [dif_pos q.isLt, dif_pos T.head.isLt]
    rw [hlu]
    cases hM : M q T.head with
    | none =>
      rw [Constant14.transitionCode, extStep, hM]
      dsimp only [encodeExtCfg, Constant14.directionCode, Constant14.stateCode]
      refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
      refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem T.head.isLt)) hg fun w hw => ?_
      obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
      rw [zfcUpdateTape_app hg (vnNat_lt_mem T.head.isLt) hw]
      by_cases hmp : m = pos
      · subst hmp; rw [if_pos rfl, happ m, sub_self]; rfl
      · have hne : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
        rw [if_neg hne]
    | some pairOut =>
      rcases pairOut with ⟨q', ⟨sym, d⟩⟩
      cases d with
      | left =>
        rw [Constant14.transitionCode, extStep, hM]
        dsimp only [encodeExtCfg, Constant14.directionCode]
        refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
        obtain ⟨hg', happ'⟩ := encodeTape_funs_and_app ((T.write sym).move Dir.left) (pos - 1)
        refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem sym.isLt)) hg' fun w hw => ?_
        obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
        rw [zfcUpdateTape_app hg (vnNat_lt_mem sym.isLt) hw, happ' m, Tape.move_left_nth]
        have hidx : m - (pos - 1) - 1 = m - pos := by omega
        rw [hidx, Tape.write_nth]
        by_cases hmp : m = pos
        · subst hmp; rw [if_pos rfl, sub_self, if_pos rfl]
        · have hne1 : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
          have hne2 : m - pos ≠ 0 := by omega
          rw [if_neg hne1, if_neg hne2, happ m]
      | right =>
        rw [Constant14.transitionCode, extStep, hM]
        dsimp only [encodeExtCfg, Constant14.directionCode]
        refine congrArg (ZFSet.pair _) (congrArg₂ ZFSet.pair rfl ?_)
        obtain ⟨hg', happ'⟩ := encodeTape_funs_and_app ((T.write sym).move Dir.right) (pos + 1)
        refine funs_ext (zfcUpdateTape_mem_funs hg (vnNat_lt_mem sym.isLt)) hg' fun w hw => ?_
        obtain ⟨m, rfl⟩ := mem_intSet_iff.mp hw
        rw [zfcUpdateTape_app hg (vnNat_lt_mem sym.isLt) hw, happ' m, Tape.move_right_nth]
        have hidx : m - (pos + 1) + 1 = m - pos := by omega
        rw [hidx, Tape.write_nth]
        by_cases hmp : m = pos
        · subst hmp; rw [if_pos rfl, sub_self, if_pos rfl]
        · have hne1 : encodeInt m ≠ encodeInt pos := fun h => hmp (encodeInt_injective h)
          have hne2 : m - pos ≠ 0 := by omega
          rw [if_neg hne1, if_neg hne2, happ m]

private lemma iterate_nextStepVal_eq {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) :
    (zfcApp (nextStepVal M))^[k] (encodeExtCfg (extInit n)) =
      encodeExtCfg ((extStep M)^[k] (extInit n)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    obtain ⟨_, happ⟩ := nextStepVal_funs_and_app M
    rw [happ _ (encodeExtCfg_mem _), zfcStepFn_encodeExtCfg]

private lemma ev_orbit_range {f x0 : ZFSet.{0}}
    (hfunc : ∃ X Y : ZFSet.{0}, f ∈ ZFSet.funs X Y) :
    stdEv ![ZFSet.range (fun k : ℕ => (zfcApp f)^[k] x0), f, x0] Constant14.orbit := by
  let O := ZFSet.range (fun k : ℕ => (zfcApp f)^[k] x0)
  unfold Constant14.orbit
  rw [stdEv_and]
  refine ⟨?_, ?_⟩
  · rw [ev_nest1 SetTheory.IsFunction.dfn (et_bvar2 O f _), ev_IsFunction]
    exact hfunc
  · rw [stdEv_all]
    intro z
    rw [stdEv_iff]
    rw [ev_faf_mem (et_bvar1 z _) (et_bvar3 _ z O _)]
    rw [stdEv_all]
    have hO_iff : z ∈ O ↔ ∀ A : ZFSet.{0}, (x0 ∈ A ∧ ∀ y ∈ A, zfcApp f y ∈ A) → z ∈ A := by
      constructor
      · intro hzO A ⟨hx0, hclosed⟩
        obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hzO
        clear hzO
        induction k with
        | zero => exact hx0
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hclosed _ ih
      · intro hall
        refine hall O ⟨ZFSet.mem_range.mpr ⟨0, rfl⟩, ?_⟩
        intro y hy
        obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hy
        exact ZFSet.mem_range.mpr ⟨k + 1, Function.iterate_succ_apply' _ k x0⟩
    rw [hO_iff]
    symm
    refine forall_congr' fun A => ?_
    rw [stdEv_imp, stdEv_and]
    refine imp_congr (and_congr ?_ ?_)
      (ev_faf_mem (et_bvar2 A z _) (et_bvar2 _ A _))
    · exact ev_faf_mem (et_bvar5 A z O f x0 _) (et_bvar2 _ A _)
    · rw [ev_faf_ball (et_bvar1 A _)]
      refine forall₂_congr fun y _ => ?_
      exact ev_faf_mem
        (et_comp2 ev_value (et_bvar6 y A A z O f _) (et_bvar1 y _))
        (et_bvar4 _ y A A _)

private lemma multiStep_agrees_with_extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ∀ (k : ℕ) (qk : Fin n) (Tk : Tape (Fin 2)),
      M.multiStep (Machine.init []) k = some ⟨some qk, Tk⟩ →
        ((extStep M)^[k] (extInit n)).1 = some qk ∧
          ((extStep M)^[k] (extInit n)).2.2 = Tk := by
  intro k
  induction k with
  | zero =>
    intro qk Tk h0
    simp only [Machine.multiStep_zero, Machine.init, Fin.default_eq_zero, Option.some.injEq,
      Cfg.mk.injEq] at h0
    rcases h0 with ⟨hq, hT⟩
    subst hq hT
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro qk1 Tk1 hsucc
    rw [Machine.multiStep_succ] at hsucc
    cases hmk : M.multiStep (Machine.init []) k with
    | none =>
      rw [hmk] at hsucc; simp at hsucc
    | some cfg =>
      rw [hmk, Option.bind_some] at hsucc
      rcases cfg with ⟨qOpt, Tk⟩
      cases qOpt with
      | none =>
        simp [Machine.step] at hsucc
      | some qk =>
        obtain ⟨hq_ih, hT_ih⟩ := ih qk Tk hmk
        simp only [Machine.step] at hsucc
        cases hMq : M qk Tk.head with
        | none =>
          rw [hMq] at hsucc; simp at hsucc
        | some out =>
          rw [hMq, Option.map_some, Option.some.injEq] at hsucc
          rcases out with ⟨qNext, ⟨sym, d⟩⟩
          injection hsucc with hqN hTN
          subst hqN hTN
          rw [Function.iterate_succ_apply']
          rcases hext : (extStep M)^[k] (extInit n) with ⟨c1, posk, cT⟩
          rw [hext] at hq_ih hT_ih
          dsimp only at hq_ih hT_ih
          subst hq_ih hT_ih
          simp [extStep, hMq]

private lemma not_stdEv_halts {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (hM : ¬ M.IsHalting) :
    ¬ stdEv (Fin.elim0 : Fin 0 → ZFSet.{0}) (Constant14.halts M) := by
  intro hhalts
  rw [stdEv_e0 (Fin.elim0 : Fin 0 → ZFSet.{0}) ![]] at hhalts
  unfold Constant14.halts at hhalts
  rw [ev_faf_bexs (et_const0 dc_integers ![])] at hhalts
  obtain ⟨m, _, hm_body⟩ := hhalts
  rw [ev_faf_bexs
    (et_comp2 ev_function (et_const0 (dc_numeral 2) _) (et_const0 dc_integers _))] at hm_body
  obtain ⟨g, _, hg_body⟩ := hm_body
  let target := ZFSet.pair (vnNat n) (ZFSet.pair m g)
  let Fstep := nextStepVal M
  let x0 := encodeExtCfg (extInit n)
  let O := ZFSet.range (fun k : ℕ => (zfcApp Fstep)^[k] x0)
  have htarget : EvalTermAt (g :> ZFSet.funs intSet (vnNat 2) :> m :> intSet :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      target :=
    et_comp2 ev_kpair (et_const0 (dc_numeral n) _)
      (et_comp2 ev_kpair (et_bvar3 g _ m _) (et_bvar1 g _))
  unfold stdEv at hg_body
  rw [ev_all'] at hg_body
  have hv1 := (ev_imp' _ _ _ _).mp (hg_body target) ((htarget target).mpr rfl)
  rw [ev_all'] at hv1
  have horbit_nest : stdEv (O :> target :> g :> ZFSet.funs intSet (vnNat 2) :> m :> intSet :> ![])
      (Semiformula.nestFormulaeFunc Constant14.orbit
        (Semiformula.nestFormulaeFunc (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) ![] :>
          Semiformula.nestFormulaeFunc Constant14.initialConfig ![] :> ![])) := by
    rw [ev_nestFunc2_raw Constant14.orbit
      (et_const0 (dc_nextStep M) _) (et_const0 (dc_initialConfig n) _) O]
    exact ev_orbit_range ⟨cfgSetVal (n + 1), cfgSetVal (n + 1), (nextStepVal_funs_and_app M).1⟩
  have hmem_O := (ev_imp' _ _ _ _).mp (hv1 O) horbit_nest
  rw [ev_mem'] at hmem_O
  have htarget_in_O : target ∈ O := by simpa [tval_bvar] using hmem_O
  obtain ⟨k, hk⟩ := ZFSet.mem_range.mp htarget_in_O
  rw [iterate_nextStepVal_eq M k] at hk
  dsimp [encodeExtCfg, target] at hk
  obtain ⟨hq_eq, _⟩ := ZFSet.pair_injective hk
  have hcode_eq : Constant14.stateCode ((extStep M)^[k] (extInit n)).1 = n :=
    vnNat_injective hq_eq
  have hnot_after : ¬ M.HaltsAfter (Machine.init []) k :=
    fun ha => hM ((Machine.isHalting_iff_exists_haltsAt M).mpr ⟨k, ha⟩)
  obtain ⟨qk, Tk, hms⟩ := Machine.exists_of_not_haltsAfter M (Machine.init []) k hnot_after
  obtain ⟨hstate, _⟩ := multiStep_agrees_with_extStep M k qk Tk hms
  rw [hstate] at hcode_eq
  dsimp [Constant14.stateCode] at hcode_eq
  exact absurd hcode_eq (Nat.ne_of_lt qk.isLt)

theorem h3_main : OMA.R_Constant14_c14_ge_4_R1.H3 := by
  intro tr hverum hfalsum heq hmem hnrel hand hor hall hexs n hn M hM htr
  have hiff := tr_iff_stdEv tr hverum hfalsum heq hmem hnrel hand hor hall hexs
    (Constant14.halts M) (Fin.elim0 : Fin 0 → ZFSet.{0})
  exact not_stdEv_halts M hM (hiff.mp htr)

end C14H3Proof



namespace Constant14.DeskHalting

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver
open OMA.R_Constant14_c14_ge_4_R1

/-- The merged proof of soundness in the standard set model also proves
consistency of the particular calculus used here. -/
theorem consistent : ¬ Entailment.Provable 𝗭𝗙𝗖 (⊥ : SetTheorySentence) :=
  fun h => (ev_falsum_c _ _).mp (sound_theory zfsetModel h)

/-- The two directions use different results. Finite halting traces give
formal proofs in ZFC. Standard-model soundness excludes a formal proof
of halting for a machine which actually runs forever. -/
theorem stops_iff_provable {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n)) :
    (∃ k, m.multiStep (Machine.init []) k = none) ↔ Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts m) := by
  refine ⟨C14Stage2.zfc_proves_halts m, ?_⟩
  intro hp
  by_contra h
  have nh : ¬ m.IsHalting := by
    intro yes
    obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt m).mp yes
    exact h ⟨k+1, hk⟩
  have hs := sound_theory zfsetModel hp
  refine C14H3Proof.h3_main (fun {k} e σ => exEv.choose e (Empty.elim : Empty → ZFSet.{0}) σ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n m nh hs
  · intro k e
    exact (ev_verum_c e _).2 trivial
  · intro k e hf
    exact (ev_falsum_c e _).1 hf
  · intro k e i j
    rw [ev_rel_eq_c]
    simp [tv_bvar]
  · intro k e i j
    rw [ev_rel_mem_c]
    simp [tv_bvar]
  · intro k l e r v
    exact ev_nrel_c e _ r v
  · intro k e p q
    exact ev_and_c e _ p q
  · intro k e p q
    exact ev_or_c e _ p q
  · intro k e p
    exact ev_all_c e _ p
  · intro k e p
    exact ev_exs_c e _ p

end Constant14.DeskHalting


/-! Direct finite certificates for the sequent calculus and ZFC axioms used
in the pinned halting statement. All decisions made by the verifier are on
finite syntax. -/
namespace Constant14.DirectSearch

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

inductive Tree where
  | atom (n : Nat)
  | pair (a b : Tree)
  deriving DecidableEq, Repr

private abbrev Tm (n : Nat) := Semiterm ℒₛₑₜ Nat n
private abbrev Fm (n : Nat) := SetTheorySemiproposition n
private abbrev Seq := Sequent ℒₛₑₜ

def term (n i : Nat) : Tm n :=
  if h : i < n then .bvar ⟨i, h⟩ else .fvar (i - n)

def termCode {n} : Tm n → Nat
  | .bvar i => i.val
  | .fvar i => n + i
  | .func f _ => nomatch f

@[simp] theorem term_roundtrip {n} (t : Tm n) : term n (termCode t) = t := by
  cases t with
  | bvar i => simp [term, termCode, i.isLt]
  | fvar i => simp [term, termCode]
  | func f _ => exact f.elim

private def args (n i j : Nat) : Fin 2 → Tm n := ![term n i, term n j]

@[simp] private theorem args_roundtrip {n} (v : Fin 2 → Tm n) :
    args n (termCode (v 0)) (termCode (v 1)) = v := by
  funext i
  fin_cases i <;> simp [args]

private def predSymbol (mem : Bool) : Language.Set.Rel 2 :=
  if mem then .mem else .eq

def formula (n : Nat) : Tree → Fm n
  | .atom 0 => .verum
  | .pair (.atom 2) (.pair (.atom i) (.atom j)) => .rel .eq (args n i j)
  | .pair (.atom 3) (.pair (.atom i) (.atom j)) => .rel .mem (args n i j)
  | .pair (.atom 4) (.pair (.atom i) (.atom j)) => .nrel .eq (args n i j)
  | .pair (.atom 5) (.pair (.atom i) (.atom j)) => .nrel .mem (args n i j)
  | .pair (.atom 6) (.pair a b) => .and (formula n a) (formula n b)
  | .pair (.atom 7) (.pair a b) => .or (formula n a) (formula n b)
  | .pair (.atom 8) a => .all (formula (n+1) a)
  | .pair (.atom 9) a => .exs (formula (n+1) a)
  | _ => .falsum
termination_by t => sizeOf t

private def atomCode {n k} (tag : Nat) (r : Language.Set.Rel k) (v : Fin k → Tm n) : Tree :=
  match r, v with
  | .eq, w => .pair (.atom tag) (.pair (.atom (termCode (w 0))) (.atom (termCode (w 1))))
  | .mem, w => .pair (.atom (tag+1)) (.pair (.atom (termCode (w 0))) (.atom (termCode (w 1))))

def quoteFormula {n} : Fm n → Tree
  | .verum => .atom 0
  | .falsum => .atom 1
  | .rel r v => atomCode 2 r v
  | .nrel r v => atomCode 4 r v
  | .and p q => .pair (.atom 6) (.pair (quoteFormula p) (quoteFormula q))
  | .or p q => .pair (.atom 7) (.pair (quoteFormula p) (quoteFormula q))
  | .all p => .pair (.atom 8) (quoteFormula p)
  | .exs p => .pair (.atom 9) (quoteFormula p)

@[simp] theorem formula_roundtrip {n} (p : Fm n) : formula n (quoteFormula p) = p := by
  induction p with
  | verum | falsum => simp [quoteFormula, formula]
  | rel r v | nrel r v => cases r <;> simp [quoteFormula, atomCode, formula]
  | and p q hp hq | or p q hp hq => simp [quoteFormula, formula, hp, hq]
  | all p hp | exs p hp => simp [quoteFormula, formula, hp]

private instance (n : Nat) : DecidableEq (Fm n) :=
  fun a b => decidable_of_iff (quoteFormula a = quoteFormula b)
    ⟨fun h => by simpa only [formula_roundtrip] using congrArg (formula n) h,
     congrArg quoteFormula⟩

private instance (d g : Seq) : Decidable (d ⊆ g) :=
  decidable_of_iff (d.toFinset ⊆ g.toFinset) (by
    constructor
    · intro incl a ha
      exact Multiset.mem_toFinset.mp (incl (Multiset.mem_toFinset.mpr ha))
    · intro incl a ha
      exact Multiset.mem_toFinset.mpr (incl (Multiset.mem_toFinset.mp ha)))

def context : Tree → Seq
  | .atom _ => 0
  | .pair p ps => formula 0 p ::ₘ context ps

private theorem context_onto (s : Seq) : ∃ t, context t = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨.atom 0, rfl⟩
  | cons p ps ih =>
    obtain ⟨t, rfl⟩ := ih
    exact ⟨.pair (quoteFormula p) t, by simp [context]⟩

-- Only the completeness proof needs to choose a spelling of an unordered sequent.
private noncomputable def ctxCode (s : Seq) : Tree := (context_onto s).choose
@[simp] private theorem context_ctxCode (s : Seq) : context (ctxCode s) = s :=
  (context_onto s).choose_spec

private abbrev Derivable (s : Seq) := Nonempty (Derivation s)
private inductive Step where
  | reject
  | zero (c : Seq) (sound : Derivable c)
  | one (p c : Seq) (sound : Derivable p → Derivable c)
  | two (p q c : Seq) (sound : Derivable p → Derivable q → Derivable c)

private def Step.test (step : Step) (left right : Seq → Bool) (s : Seq) : Bool :=
  match step with
  | .reject => false
  | .zero c _ => decide (s = c)
  | .one p c _ => decide (s = c) && left p
  | .two p q c _ => decide (s = c) && left p && right q

private theorem Step.correct (step : Step) {a b : Seq → Bool}
    (ha : ∀ p, a p = true → Derivable p) (hb : ∀ p, b p = true → Derivable p)
    (s : Seq) (h : step.test a b s = true) : Derivable s := by
  cases step with
  | reject => simp [test] at h
  | zero c hc => simpa [test] using (show Derivable s from (of_decide_eq_true h) ▸ hc)
  | one p c hc =>
    simp [test] at h
    exact h.1 ▸ hc (ha p h.2)
  | two p q c hc =>
    simp [test] at h
    obtain ⟨⟨rfl, hp⟩, hq⟩ := h
    exact hc (ha p hp) (hb q hq)

private def num : Tree → Nat | .atom n => n | .pair _ _ => 0
private abbrev unitTree := Tree.atom 0

private def instruction (tag : Nat) (x y z : Tree) : Step :=
  match tag with
  | 0 =>
    let rel := predSymbol (num x != 0)
    let v := args 0 (num y) (num z)
    .zero ⦃.rel rel v, .nrel rel v⦄ ⟨.identity rel v⟩
  | 1 =>
    let g := context x
    let d := context y
    let f := formula 0 z
    .two (g + ⦃f⦄) (d + ⦃∼f⦄) (g + d) (fun ⟨u⟩ ⟨v⟩ => ⟨.cut u v⟩)
  | 2 =>
    let d := context x
    let g := context y
    if h : d ⊆ g then .one d g (fun ⟨u⟩ => ⟨.contraction u h⟩) else .reject
  | 3 => .zero ⦃⊤⦄ ⟨.verum⟩
  | 4 =>
    let g := context x
    let p := formula 0 y
    let q := formula 0 z
    .one (g + ⦃p, q⦄) (g + ⦃p ⋎ q⦄) (fun ⟨u⟩ => ⟨.or u⟩)
  | 5 =>
    let g := context x
    let p := formula 0 y
    let q := formula 0 z
    .two (g + ⦃p⦄) (g + ⦃q⦄) (g + ⦃p ⋏ q⦄) (fun ⟨u⟩ ⟨v⟩ => ⟨.and u v⟩)
  | 6 =>
    let g := context x
    let p := formula 1 y
    .one (g⁺ + ⦃p.free⦄) (g + ⦃∀¹ p⦄) (fun ⟨u⟩ => ⟨.all u⟩)
  | 7 =>
    let g := context x
    let p := formula 1 y
    let t := term 0 (num z)
    .one (g + ⦃p/[t]⦄) (g + ⦃∃¹ p⦄) (fun ⟨u⟩ => ⟨.exs u⟩)
  | _ => .reject

private def readInstruction : Tree → Step
  | .pair (.atom t) (.pair x (.pair y z)) => instruction t x y z
  | _ => .reject

def checks : Tree → Seq → Bool
  | .pair (.pair op a) b => (readInstruction op).test (checks a) (checks b)
  | _ => fun _ => false

private def node (tag : Nat) (x y z a b : Tree) : Tree :=
  .pair (.pair (.pair (.atom tag) (.pair x (.pair y z))) a) b

private theorem checks_node (tag : Nat) (x y z a b : Tree) (s : Seq) :
    checks (node tag x y z a b) s =
    (instruction tag x y z).test (checks a) (checks b) s := by
  rw [node, checks, readInstruction]

theorem checks_sound : (t : Tree) → ∀ s, checks t s = true → Derivable s
  | .atom _, _, h => by simp [checks] at h
  | .pair (.atom _) _, _, h => by simp [checks] at h
  | .pair (.pair op a) b, s, h =>
    (readInstruction op).correct (checks_sound a) (checks_sound b) s (by simpa [checks] using h)

theorem checks_complete {s : Seq} (proof : Derivation s) : ∃ t, checks t s = true := by
  induction proof with
  | identity rel v =>
    cases rel with
    | eq =>
      exact ⟨node 0 (.atom 0) (.atom (termCode (v 0))) (.atom (termCode (v 1))) unitTree unitTree,
        by simp [checks_node, instruction, num, predSymbol, Step.test]⟩
    | mem =>
      exact ⟨node 0 (.atom 1) (.atom (termCode (v 0))) (.atom (termCode (v 1))) unitTree unitTree,
        by simp [checks_node, instruction, num, predSymbol, Step.test]⟩
  | @cut g f d _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    exact ⟨node 1 (ctxCode g) (ctxCode d) (quoteFormula f) a b,
      by simp [checks_node, instruction, Step.test, ha, hb]⟩
  | @contraction d g _ sub ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨node 2 (ctxCode d) (ctxCode g) unitTree a unitTree,
      by simp [checks_node, instruction, Step.test, sub, ha]⟩
  | verum => exact ⟨node 3 unitTree unitTree unitTree unitTree unitTree, by simp [checks_node, instruction, Step.test]⟩
  | @or g p q _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨node 4 (ctxCode g) (quoteFormula p) (quoteFormula q) a unitTree,
      by simp [checks_node, instruction, Step.test, ha]⟩
  | @and g p q _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    exact ⟨node 5 (ctxCode g) (quoteFormula p) (quoteFormula q) a b,
      by simp [checks_node, instruction, Step.test, ha, hb]⟩
  | @all g p _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨node 6 (ctxCode g) (quoteFormula p) unitTree a unitTree,
      by simp [checks_node, instruction, Step.test, ha]⟩
  | @exs g p t _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨node 7 (ctxCode g) (quoteFormula p) (.atom (termCode t)) a unitTree,
      by simp [checks_node, instruction, Step.test, num, ha]⟩

private def zl (p : SetTheorySentence) (h : p ∈ 𝗭𝗙) : {s : SetTheorySentence // s ∈ 𝗭𝗙𝗖} :=
  ⟨p, Or.inl h⟩

private def law : Tree → {s : SetTheorySentence // s ∈ 𝗭𝗙𝗖}
  | .atom 0 => zl _ (.axiom_of_equality _ .refl)
  | .atom 1 => zl _ (.axiom_of_equality _ .symm)
  | .atom 2 => zl _ (.axiom_of_equality _ .trans)
  | .atom 3 => zl _ (.axiom_of_equality _ (.relExt Language.Set.Rel.eq))
  | .atom 4 => zl _ (.axiom_of_equality _ (.relExt Language.Set.Rel.mem))
  | .atom 5 => zl _ .axiom_of_empty_set
  | .atom 6 => zl _ .axiom_of_extentionality
  | .atom 7 => zl _ .axiom_of_pairing
  | .atom 8 => zl _ .axiom_of_union
  | .atom 9 => zl _ .axiom_of_power_set
  | .atom 10 => zl _ .axiom_of_infinity
  | .atom 11 => zl _ .axiom_of_foundation
  | .atom _ => ⟨Axiom.choice, Or.inr rfl⟩
  | .pair (.atom 0) t => zl _ (.axiom_of_separation (formula 1 t))
  | .pair _ t => zl _ (.axiom_of_replacement (formula 2 t))

private theorem law_onto (s : SetTheorySentence) (h : s ∈ 𝗭𝗙𝗖) : ∃ t, (law t).val = s := by
  rcases h with h | h
  · cases h with
    | axiom_of_equality p hp =>
      cases hp with
      | refl => exact ⟨.atom 0, rfl⟩
      | symm => exact ⟨.atom 1, rfl⟩
      | trans => exact ⟨.atom 2, rfl⟩
      | funcExt f => exact f.elim
      | relExt r =>
        cases r with
        | eq => exact ⟨.atom 3, rfl⟩
        | mem => exact ⟨.atom 4, rfl⟩
    | axiom_of_empty_set => exact ⟨.atom 5, rfl⟩
    | axiom_of_extentionality => exact ⟨.atom 6, rfl⟩
    | axiom_of_pairing => exact ⟨.atom 7, rfl⟩
    | axiom_of_union => exact ⟨.atom 8, rfl⟩
    | axiom_of_power_set => exact ⟨.atom 9, rfl⟩
    | axiom_of_infinity => exact ⟨.atom 10, rfl⟩
    | axiom_of_foundation => exact ⟨.atom 11, rfl⟩
    | axiom_of_separation p => exact ⟨.pair (.atom 0) (quoteFormula p), by simp [law, zl]⟩
    | axiom_of_replacement p => exact ⟨.pair (.atom 1) (quoteFormula p), by simp [law, zl]⟩
  · exact ⟨.atom 12, (show s = Axiom.choice from h).symm⟩

private def laws : Tree → Multiset SetTheorySentence
  | .atom _ => 0
  | .pair a b => (law a).val ::ₘ laws b

private theorem laws_mem (t : Tree) : ∀ s ∈ laws t, s ∈ 𝗭𝗙𝗖 := by
  induction t with
  | atom n => simp [laws]
  | pair a b _ ih =>
    intro s hs
    rcases Multiset.mem_cons.mp hs with rfl | hb
    · exact (law a).property
    · exact ih s hb

private theorem laws_onto (ss : Multiset SetTheorySentence) (h : ∀ s ∈ ss, s ∈ 𝗭𝗙𝗖) :
    ∃ t, laws t = ss := by
  induction ss using Multiset.induction_on with
  | empty => exact ⟨.atom 0, rfl⟩
  | cons s ss ih =>
    obtain ⟨a, ha⟩ := law_onto s (h s (Multiset.mem_cons_self s ss))
    obtain ⟨b, hb⟩ := ih (fun p hp => h p (Multiset.mem_cons_of_mem hp))
    exact ⟨.pair a b, by simp only [laws, ha, hb]⟩

private def sequentOf (σ : SetTheorySentence) (ss : Multiset SetTheorySentence) : Seq :=
  (⦃σ⦄ + ∼ss).map Rewriting.emb

def accepts (σ : SetTheorySentence) : Tree → Bool
  | .atom _ => false
  | .pair a p => checks p (sequentOf σ (laws a))

theorem accepts_iff (σ : SetTheorySentence) :
    (∃ t, accepts σ t = true) ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | atom n => simp [accepts] at ht
    | pair a p =>
      obtain ⟨d⟩ := checks_sound p _ ht
      exact ⟨⟨laws a, laws_mem a, d⟩⟩
  · rintro ⟨⟨ss, h, d⟩⟩
    obtain ⟨a, rfl⟩ := laws_onto ss h
    obtain ⟨p, hp⟩ := checks_complete d
    exact ⟨.pair a p, hp⟩

/-- Positive digits with a continuation flag. No unary run proportional to
the variable index is required. -/
def digits : Nat → List Bool
  | 0 => [false]
  | n+1 => true :: decide (n % 2 = 1) :: digits (n / 2)
termination_by n => n

def readDigits : List Bool → Option (Nat × List Bool)
  | false :: rest => some (0, rest)
  | true :: b :: rest => do
    let (n, tail) ← readDigits rest
    return (2 * n + b.toNat + 1, tail)
  | _ => none

private theorem read_digits (n : Nat) (tail : List Bool) :
    readDigits (digits n ++ tail) = some (n, tail) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [digits, readDigits]
    | succ n =>
      have h := ih (n / 2) (by omega)
      by_cases odd : n % 2 = 1
      · simp [digits, readDigits, h, odd]
        omega
      · simp [digits, readDigits, h, odd]
        omega

/-- A pair is a one-bit instruction followed by the two subtrees. -/
def bits : Tree → List Bool
  | .atom n => false :: digits n
  | .pair a b => true :: (bits a ++ bits b)

def unpack : Nat → List Bool → Option (Tree × List Bool)
  | _+1, false :: tail => do
    let (n, rest) ← readDigits tail
    return (.atom n, rest)
  | k+1, true :: tail => do
    let (a, rest) ← unpack k tail
    let (b, last) ← unpack k rest
    return (.pair a b, last)
  | _, _ => none

theorem unpack_bits (t : Tree) : ∀ fuel ≥ (bits t).length, ∀ tail,
    unpack fuel (bits t ++ tail) = some (t, tail) := by
  induction t with
  | atom n =>
    intro fuel enough tail
    cases fuel with
    | zero => simp [bits] at enough
    | succ k => simp [bits, unpack, read_digits]
  | pair a b ha hb =>
    intro fuel enough tail
    simp only [bits, List.length_cons, List.length_append] at enough
    cases fuel with
    | zero => omega
    | succ k =>
      have la : (bits a).length ≤ k := by omega
      have lb : (bits b).length ≤ k := by omega
      simp [bits, unpack, List.append_assoc, ha k la, hb k lb]

def acceptsWord (σ : SetTheorySentence) (word : List Bool) : Bool :=
  match unpack word.length word with
  | some (t, []) => accepts σ t
  | _ => false

theorem word_iff (σ : SetTheorySentence) :
    (∃ word, acceptsWord σ word = true) ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  rw [← accepts_iff]
  constructor
  · rintro ⟨w, h⟩
    unfold acceptsWord at h
    split at h
    · exact ⟨_, h⟩
    · contradiction
  · rintro ⟨t, ht⟩
    refine ⟨bits t, ?_⟩
    have h := unpack_bits t (bits t).length le_rfl []
    simpa [acceptsWord, show unpack (bits t).length (bits t) = some (t, []) by simpa using h] using ht

namespace Program

/-- These prefix-coded instructions build the certificate on a stack.
`dup` lets a later node refer twice to a single earlier subtree. -/
inductive Op where
  | zero | pair | dup | verum | digit (bit : Bool)
  deriving DecidableEq, Repr

def code : Op → List Bool
  | .zero => [false, false]
  | .pair => [false, true]
  | .dup => [true, false]
  | .verum => [true, true, false]
  | .digit b => [true, true, true, b]

def decode : List Bool → Option (List Op)
  | [] => some []
  | false :: false :: w => (Op.zero :: ·) <$> decode w
  | false :: true :: w => (Op.pair :: ·) <$> decode w
  | true :: false :: w => (Op.dup :: ·) <$> decode w
  | true :: true :: false :: w => (Op.verum :: ·) <$> decode w
  | true :: true :: true :: b :: w => (Op.digit b :: ·) <$> decode w
  | _ => none

theorem decode_code (p : List Op) : decode (p.flatMap code) = some p := by
  induction p with
  | nil => rfl
  | cons op p ih => cases op <;> simp [List.flatMap_cons, code, decode, ih]

private def truthProof := node 3 unitTree unitTree unitTree unitTree unitTree

def action : Op → List Tree → Option (List Tree)
  | .zero, s => some (.atom 0 :: s)
  | .pair, b :: a :: s => some (.pair a b :: s)
  | .dup, t :: s => some (t :: t :: s)
  | .verum, s => some (truthProof :: s)
  | .digit b, .atom n :: s => some (.atom (2 * n + b.toNat + 1) :: s)
  | _, _ => none

def run : List Op → List Tree → Option (List Tree)
  | [], s => some s
  | op :: p, s => (action op s).bind (run p)

theorem run_append (p q : List Op) (s : List Tree) :
    run (p ++ q) s = (run p s).bind (run q) := by
  induction p generalizing s with
  | nil => rfl
  | cons op p ih => cases h : action op s <;> simp [run, h, ih]

private def atomProgram : Nat → List Op
  | 0 => [.zero]
  | n+1 => atomProgram (n / 2) ++ [.digit (decide (n % 2 = 1))]
termination_by n => n

private theorem atomProgram_push (n : Nat) (s : List Tree) :
    run (atomProgram n) s = some (.atom n :: s) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [atomProgram, run, action]
    | succ n =>
      have hr := ih (n/2) (by omega)
      by_cases odd : n % 2 = 1 <;>
        simp [atomProgram, run_append, hr, run, action, odd] <;> omega

def emit : Tree → List Op
  | .atom n => atomProgram n
  | .pair a b =>
    if Tree.pair a b = truthProof then [.verum]
    else if a = b then emit a ++ [.dup, .pair]
    else emit a ++ emit b ++ [.pair]

theorem emit_push (t : Tree) (s : List Tree) : run (emit t) s = some (t :: s) := by
  induction t generalizing s with
  | atom n => exact atomProgram_push n s
  | pair a b ha hb =>
    by_cases top : Tree.pair a b = truthProof
    · simp [emit, top, run, action]
    · by_cases eq : a = b
      · subst b
        simp [emit, top, run_append, ha, run, action]
      · simp [emit, top, eq, run_append, ha, hb, run, action]

def acceptsProgram (σ : SetTheorySentence) (w : List Bool) : Bool :=
  match decode w with
  | some p => match run p [] with
    | some [t] => accepts σ t
    | _ => false
  | none => false

theorem accepts_iff_provable (σ : SetTheorySentence) :
    (∃ w, acceptsProgram σ w = true) ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  rw [← accepts_iff]
  constructor
  · rintro ⟨w, hw⟩
    unfold acceptsProgram at hw
    split at hw
    · split at hw
      · exact ⟨_, hw⟩
      · contradiction
    · contradiction
  · rintro ⟨t, ht⟩
    refine ⟨(emit t).flatMap code, ?_⟩
    simp [acceptsProgram, decode_code, emit_push, ht]

/-- A seven-bit complete proof of verum, including its empty axiom list. -/
theorem seven_bits : acceptsProgram ⊤ [false,false,true,true,false,false,true] = true := by
  decide +kernel

private def frame : Tree := .pair (.pair (.atom 3) (.pair unitTree (.pair unitTree unitTree))) unitTree

private def pushes (i : Nat) : List Op := [.zero] ++ emit frame ++ List.replicate (i+1) .zero
private def joins (j : Nat) : List Op := List.replicate (j+2) .pair

private theorem run_zeroes (i : Nat) (s : List Tree) :
    run (List.replicate i .zero) s = some (List.replicate i unitTree ++ s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ', run_append, ih, List.replicate_succ]
    rfl

private theorem run_pushes (i : Nat) :
    run (pushes i) [] = some (List.replicate (i+1) unitTree ++ [frame, unitTree]) := by
  simp only [pushes, run_append, run, action, Option.bind_some, emit_push, run_zeroes]

private theorem length_joins (j : Nat) (s r : List Tree) (h : run (List.replicate j .pair) s = some r) :
    s.length = r.length + j := by
  induction j generalizing s with
  | zero => simpa [run] using congrArg (fun o => (o.getD []).length) h
  | succ j ih =>
    rcases s with _ | ⟨b, _ | ⟨a, s⟩⟩
    · simp [List.replicate_succ, run, action] at h
    · simp [List.replicate_succ, run, action] at h
    · simp only [List.replicate_succ, run, action, Option.bind_some] at h
      have := ih _ h
      simp only [List.length_cons] at this ⊢
      omega

private theorem combine (i : Nat) (t : Tree) (s : List Tree) :
    ∃ u, run (List.replicate i .pair) (t :: (List.replicate i unitTree ++ s)) = some (u :: s) := by
  induction i generalizing t with
  | zero => exact ⟨t, rfl⟩
  | succ i ih =>
    obtain ⟨u, hu⟩ := ih (.pair unitTree t)
    exact ⟨u, by simpa [List.replicate_succ, run, action] using hu⟩

private def leftBits (i : Nat) := (pushes i).flatMap code
private def rightBits (j : Nat) := (joins j).flatMap code

private theorem compare_depths (i j : Nat) :
    acceptsProgram ⊤ (leftBits i ++ rightBits j) = true ↔ i = j := by
  simp only [acceptsProgram, leftBits, rightBits, ← List.flatMap_append, decode_code,
    run_append, run_pushes, Option.bind_some]
  constructor
  · intro ok
    split at ok
    · rename_i t eq
      have h := length_joins (j+2) _ _ eq
      simp at h
      omega
    · contradiction
  · rintro rfl
    obtain ⟨u, hu⟩ := combine i unitTree [frame, unitTree]
    rw [joins, List.replicate_succ' (n := i+1), List.replicate_succ' (n := i),
      run_append, run_append, List.replicate_succ, List.cons_append, hu]
    rfl

/-- No fixed finite number of states suffices for a single read-only
left-to-right pass over all programs of this compact encoding, even at
the fixed sentence verum. A writable or multi-pass tape falls outside
these hypotheses. -/
theorem no_readonly_pass {n : Nat} (start : Fin n) (step : Fin n → Bool → Fin n) (accept : Fin n → Bool)
    (correct : ∀ w, accept (w.foldl step start) = acceptsProgram ⊤ w) : False := by
  have inj : Function.Injective (fun i : Fin (n+1) => (leftBits i.val).foldl step start) := by
    intro i j same
    have eq := congrArg (fun q => accept ((rightBits j.val).foldl step q)) same
    change accept ((rightBits j.val).foldl step ((leftBits i.val).foldl step start)) =
      accept ((rightBits j.val).foldl step ((leftBits j.val).foldl step start)) at eq
    simp only [← List.foldl_append, correct] at eq
    exact Fin.ext ((compare_depths _ _).1 (eq.trans ((compare_depths _ _).2 rfl)))
  simpa using Fintype.card_le_of_injective _ inj

end Program

namespace Shape

/-- Both instructions are single bits. Zero pushes a leaf and one joins
the top two shapes. Natural labels are represented by the shapes themselves. -/
inductive Form where
  | leaf
  | fork (left right : Form)
  deriving Repr

private def numValue : Form → Nat
  | .leaf => 0
  | .fork .leaf t => 2 * numValue t + 1
  | .fork (.fork _ _) t => 2 * numValue t + 2

private def numForm : Nat → Form
  | 0 => .leaf
  | n+1 => .fork (if n % 2 = 1 then .fork .leaf .leaf else .leaf) (numForm (n/2))
termination_by n => n

private theorem num_roundtrip (n : Nat) : numValue (numForm n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [numForm, numValue]
    | succ n =>
      have r := ih (n/2) (by omega)
      by_cases odd : n % 2 = 1 <;> simp [numForm, numValue, odd, r] <;> omega

def value : Form → Tree
  | .leaf => .atom 0
  | .fork .leaf t => .atom (numValue t)
  | .fork (.fork _ a) b => .pair (value a) (value b)

def fromTree : Tree → Form
  | .atom n => .fork .leaf (numForm n)
  | .pair a b => .fork (.fork .leaf (fromTree a)) (fromTree b)

theorem tree_roundtrip (t : Tree) : value (fromTree t) = t := by
  induction t with
  | atom n => simp [fromTree, value, num_roundtrip]
  | pair a b ha hb => simp [fromTree, value, ha, hb]

def code : Form → List Bool
  | .leaf => [false]
  | .fork a b => code a ++ code b ++ [true]

def run : List Bool → List Form → Option (List Form)
  | [], s => some s
  | false :: w, s => run w (.leaf :: s)
  | true :: w, b :: a :: s => run w (.fork a b :: s)
  | true :: _, _ => none

theorem run_code (f : Form) (s : List Form) (tail : List Bool) :
    run (code f ++ tail) s = run tail (f :: s) := by
  induction f generalizing s tail with
  | leaf => rfl
  | fork a b ha hb => simp [code, List.append_assoc, ha, hb, run]

def acceptsShape (σ : SetTheorySentence) (w : List Bool) : Bool :=
  match run w [] with
  | some [f] => accepts σ (value f)
  | _ => false

theorem accepts_iff_provable (σ : SetTheorySentence) :
    (∃ w, acceptsShape σ w = true) ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  rw [← accepts_iff]
  constructor
  · rintro ⟨w, h⟩
    unfold acceptsShape at h
    split at h
    · exact ⟨_, h⟩
    · contradiction
  · rintro ⟨t, ht⟩
    refine ⟨code (fromTree t), ?_⟩
    have h := run_code (fromTree t) [] []
    simpa [acceptsShape, show run (code (fromTree t)) [] = some [fromTree t] by simpa [run] using h,
      tree_roundtrip] using ht

end Shape

/-- Exhaustive search by length. Each invocation examines finitely many words. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private theorem word_mem (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons b w ih => cases b <;> simp [words, ih]

def searchAt (σ : SetTheorySentence) (width : Nat) := (words width).any (Program.acceptsProgram σ)

theorem search_iff (σ : SetTheorySentence) :
    (∃ width, searchAt σ width = true) ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  rw [← Program.accepts_iff_provable]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hn
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.length, List.any_eq_true.mpr ⟨w, word_mem w, hw⟩⟩

-- A proof of verum uses no premises. Its unused final subtree can be
-- arbitrarily deep, but the input must contain precisely one complete tree.
private def topPrefix : List Bool :=
  let op := Tree.pair (.atom 3) (.pair unitTree (.pair unitTree unitTree))
  [true] ++ bits unitTree ++ [true] ++ bits (.pair op unitTree)

private def leftPart (i : Fin 21) := topPrefix ++ List.replicate i.val true
private def rightPart (j : Fin 21) := List.replicate (2*(j.val+1)) false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem top_tests : ∀ i j : Fin 21,
    acceptsWord ⊤ (leftPart i ++ rightPart j) = decide (i = j) := by decide +kernel

/-- A deterministic read-only verifier which scans once from left to right
needs at least 21 states even for these 441 test inputs for the sentence ⊤. -/
theorem one_pass_requires_21 {n : Nat} (start : Fin n) (step : Fin n → Bool → Fin n)
    (accept : Fin n → Bool)
    (correct : ∀ w, accept (w.foldl step start) = acceptsWord ⊤ w) : 21 ≤ n := by
  have inj : Function.Injective (fun i : Fin 21 => (leftPart i).foldl step start) := by
    intro i j eq
    have h := congrArg (fun s => accept ((rightPart j).foldl step s)) eq
    change accept ((rightPart j).foldl step ((leftPart i).foldl step start)) =
        accept ((rightPart j).foldl step ((leftPart j).foldl step start)) at h
    simpa only [← List.foldl_append, correct, top_tests, decide_eq_true_eq,
      decide_true] using h
  simpa using Fintype.card_le_of_injective _ inj

namespace Counter
open Turing BusyBeaver

abbrev Action := Option (Option (Fin 20) × Stmt (Fin 2))
abbrev Verifier := Fin 15 → Fin 2 → Action
private def go (b : Fin 2) (d : Dir) (q : Fin 20) : Action := some (some q, ⟨b, d⟩)

/-- States 0–4 enumerate words. At entry to state 5, the head is at the
first digit. A rejecting verifier can return to state 0 with the word restored. -/
def machine (v : Verifier) : Machine (Fin 2) (Fin 20) := fun q b =>
  if h : q.val < 5 then
    match q.val with
    | 0 => if b = 0 then go 1 .right 2 else go 1 .right 1
    | 1 => if b = 0 then go 1 .left 3 else go 0 .right 0
    | 2 => go b .left 3
    | 3 => if b = 0 then go 0 .right 4 else go 1 .left 2
    | _ => go b .right 5
  else v ⟨q.val - 5, by omega⟩ b

def inc : List Bool → List Bool
  | [] => [false]
  | false :: w => true :: w
  | true :: w => false :: inc w

def pack : List Bool → List (Fin 2)
  | [] => []
  | b :: w => 1 :: (if b then 1 else 0) :: pack w

def atWord (q : Fin 20) (w : List Bool) : Cfg (Fin 2) (Fin 20) :=
  ⟨some q, Tape.mk₁ (pack w)⟩

private def config (q : Fin 20) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 20) :=
  ⟨some q, Tape.mk₂ l r⟩

private def carried : Nat → List (Fin 2)
  | 0 => []
  | k+1 => 0 :: 1 :: carried k

private def restore : Nat → List (Fin 2) → List (Fin 2)
  | 0, r => r
  | k+1, r => restore k (1 :: 0 :: r)

private theorem hop {v : Verifier} {a b : Cfg (Fin 2) (Fin 20)}
    (h : (machine v).step a = some b) : (machine v).Reaches a b :=
  Relation.ReflTransGen.single h

private theorem rewind (v : Verifier) (k : Nat) (r : List (Fin 2)) :
    (machine v).Reaches (config 3 (carried k) (1::r)) (config 5 [] (restore k (1::r))) := by
  induction k generalizing r with
  | zero =>
    have blank : ListBlank.mk ([0,0] : List (Fin 2)) = ListBlank.mk [] :=
      Quotient.sound (Or.inr ⟨2, rfl⟩)
    apply Relation.ReflTransGen.trans (b := config 2 [] (0::1::r)) (hop rfl)
    apply Relation.ReflTransGen.trans (b := config 3 [] (0::0::1::r)) (hop rfl)
    apply Relation.ReflTransGen.trans (b := config 4 [0] (0::1::r)) (hop rfl)
    have h : (machine v).step (config 4 [0] (0::1::r)) = some (config 5 [0,0] (1::r)) := rfl
    exact hop (by simpa only [config, Tape.mk₂, restore, blank] using h)
  | succ k ih =>
    apply Relation.ReflTransGen.trans (b := config 2 (1 :: carried k) (0::1::r)) (hop rfl)
    apply Relation.ReflTransGen.trans (b := config 3 (carried k) (1::0::1::r)) (hop rfl)
    exact ih (0::1::r)

private theorem carry (v : Verifier) (w : List Bool) (k : Nat) :
    (machine v).Reaches (config 0 (carried k) (pack w))
      (config 5 [] (restore k (pack (inc w)))) := by
  induction w generalizing k with
  | nil =>
    apply Relation.ReflTransGen.trans (b := config 2 (1 :: carried k) []) (hop rfl)
    apply Relation.ReflTransGen.trans (b := config 3 (carried k) [1,0]) (hop rfl)
    exact rewind v k [0]
  | cons b w ih =>
    cases b with
    | false =>
      apply Relation.ReflTransGen.trans (b := config 1 (1 :: carried k) (0::pack w)) (hop rfl)
      apply Relation.ReflTransGen.trans (b := config 3 (carried k) (1::1::pack w)) (hop rfl)
      exact rewind v k (1::pack w)
    | true =>
      apply Relation.ReflTransGen.trans (b := config 1 (1 :: carried k) (1::pack w)) (hop rfl)
      apply Relation.ReflTransGen.trans (b := config 0 (carried (k+1)) (pack w)) (hop rfl)
      exact ih (k+1)

theorem increment_reaches (v : Verifier) (w : List Bool) :
    (machine v).Reaches (atWord 0 w) (atWord 5 (inc w)) := carry v w 0

def index : List Bool → Nat
  | [] => 0
  | b :: w => 2 * index w + b.toNat + 1

@[simp] theorem index_inc (w : List Bool) : index (inc w) = index w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [inc, index]
    | true =>
      simp [inc, index, ih]
      omega

private theorem index_injective : Function.Injective index := by
  intro u
  induction u with
  | nil => rintro (_ | ⟨b,w⟩) h <;> simp_all [index]
  | cons a u ih =>
    rintro (_ | ⟨b,w⟩) h
    · simp [index] at h
    · cases a <;> cases b <;> simp [index] at h ⊢ <;> first | apply ih; omega | omega

def wordAt (n : Nat) : List Bool := inc^[n] []

theorem wordAt_succ (n : Nat) : wordAt (n+1) = inc (wordAt n) := Function.iterate_succ_apply' ..

theorem index_wordAt (n : Nat) : index (wordAt n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordAt_succ, index_inc, ih]

theorem wordAt_index (w : List Bool) : wordAt (index w) = w :=
  index_injective (index_wordAt (index w))

/-- Only earlier rejections have to return to the counter for the next
candidate to reach its verifier. -/
theorem enter_word (v : Verifier) (n : Nat)
    (returns : ∀ j < n, (machine v).Reaches (atWord 5 (wordAt (j+1))) (atWord 0 (wordAt (j+1)))) :
    (machine v).Reaches (Machine.init []) (atWord 5 (wordAt (n+1))) := by
  induction n with
  | zero => exact increment_reaches v []
  | succ n ih =>
    have prev := ih (fun j hj => returns j (by omega))
    rw [wordAt_succ (n+1)]
    exact (prev.trans (returns n (by omega))).trans (increment_reaches v _)

theorem all_words (v : Verifier)
    (returns : ∀ w, (machine v).Reaches (atWord 5 w) (atWord 0 w)) (w : List Bool) :
    (machine v).Reaches (Machine.init []) (atWord 0 w) := by
  rw [← wordAt_index w]
  cases index w with
  | zero => exact Relation.ReflTransGen.refl
  | succ n => exact (enter_word v n (fun _ _ => returns _)).trans (returns _)

abbrev Core := Fin 7 → Fin 2 → Action

/-- States 5–12 read the prefix code. They branch to a stack operation,
end of input (18), or an incomplete instruction (19). The digit operation
gets its payload on the tape. All moves here preserve the symbol. -/
def dispatch (core : Core) : Verifier := fun q b =>
  if h : q.val < 8 then
    match q.val with
    | 0 => if b = 0 then go b .left 18 else go b .right 6
    | 1 => go b .right (if b = 0 then 7 else 9)
    | 2 => if b = 0 then go b .left 19 else go b .right 8
    | 3 => go b .right (if b = 0 then 13 else 14)
    | 4 => if b = 0 then go b .left 19 else go b .right 10
    | 5 => go b .right (if b = 0 then 15 else 11)
    | 6 => if b = 0 then go b .left 19 else go b .right 12
    | _ => go b .right (if b = 0 then 16 else 17)
  else core ⟨q.val - 8, by omega⟩ b

private def header : Program.Op → List Bool
  | .digit _ => [true, true, true]
  | op => Program.code op

private def payload : Program.Op → List Bool
  | .digit b => [b]
  | _ => []

private def handler : Program.Op → Fin 20
  | .zero => 13
  | .pair => 14
  | .dup => 15
  | .verum => 16
  | .digit _ => 17

/-- On every full encoded instruction, exactly four or six ordinary
binary-machine transitions put the head at the payload or the next opcode.
This holds for every tape prefix, suffix, and implementation of the core. -/
theorem dispatch_steps (core : Core) (op : Program.Op) (l : List (Fin 2)) (w : List Bool) :
    (machine (dispatch core)).multiStep (config 5 l (pack (Program.code op ++ w)))
      (2 * (header op).length) =
      some (config (handler op) ((pack (header op)).reverse ++ l) (pack (payload op ++ w))) := by
  cases op <;> rfl

abbrev ShapeCore := Fin 13 → Fin 2 → Action

/-- States 5 and 6 decode the two single-bit instructions. States 7,
8 and 9 enter the core for a leaf, a join and end of input respectively. -/
def shapeDispatch (core : ShapeCore) : Verifier := fun q b =>
  if h : q.val < 2 then
    if q.val = 0 then
      if b = 0 then go b .left 9 else go b .right 6
    else go b .right (if b = 0 then 7 else 8)
  else core ⟨q.val - 2, by omega⟩ b

theorem shape_dispatch_steps (core : ShapeCore) (b : Bool) (l : List (Fin 2)) (w : List Bool) :
    (machine (shapeDispatch core)).multiStep (config 5 l (pack (b::w))) 2 =
      some (config (if b then 8 else 7) ((if b then 1 else 0)::1::l) (pack w)) := by
  cases b <;> rfl

end Counter

private abbrev Proves (s : SetTheorySentence) := Entailment.Provable 𝗭𝗙𝗖 s

private def embed : SetTheorySentence →ˡᶜ Fm 0 := Rewriting.emb
private def hypotheses (ss : Multiset SetTheorySentence) : Seq := (∼ss).map embed

private theorem normalized (s : SetTheorySentence) (ss : Multiset SetTheorySentence) :
    sequentOf s ss = hypotheses ss + ⦃embed s⦄ := by
  simp only [sequentOf, hypotheses, embed, Multiset.atom, Multiset.map_add,
    Multiset.map_singleton, add_comm]

private theorem explosion {p : SetTheorySentence} (hp : Proves p) (hn : Proves (∼p))
    (s : SetTheorySentence) : Proves s := by
  rcases hp with ⟨⟨a, ma, da⟩⟩
  rcases hn with ⟨⟨b, mb, db⟩⟩
  change Derivation (sequentOf p a) at da
  change Derivation (sequentOf (∼p) b) at db
  rw [normalized] at da db
  change Derivation (hypotheses b + ⦃embed (∼p)⦄) at db
  have em : embed (∼p) = ∼embed p := embed.map_neg' p
  rw [em] at db
  have cut := Derivation.cut da db
  refine ⟨⟨a + b, ?_, ?_⟩⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact ma x h
    · exact mb x h
  · change Derivation (sequentOf s (a+b))
    rw [normalized]
    have he : hypotheses (a+b) = hypotheses a + hypotheses b := by
      change ((a+b).map (∼·)).map embed = (a.map (∼·)).map embed + (b.map (∼·)).map embed
      simp only [Multiset.map_add]
    rw [he]
    exact .contraction cut (fun _ h => Multiset.mem_add.mpr (Or.inl h))

private theorem proves_top : Proves ⊤ := by
  refine ⟨⟨0, by simp, ?_⟩⟩
  change Derivation (sequentOf ⊤ 0)
  rw [normalized]
  rw [show hypotheses 0 = 0 by rfl, zero_add]
  exact .verum

open Turing BusyBeaver

/-- The physical counter starts with word 1. Word 0 is empty and the
stack verifier rejects it for every sentence. -/
def candidate (s : SetTheorySentence) (k : Nat) : Bool :=
  Program.acceptsProgram s (Counter.wordAt (k+1))

theorem candidate_iff (s : SetTheorySentence) :
    (∃ k, candidate s k = true) ↔ Proves s := by
  unfold Proves
  rw [← Program.accepts_iff_provable]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hk⟩
  · rintro ⟨w, h⟩
    rw [← Counter.wordAt_index w] at h
    cases hi : Counter.index w with
    | zero => rw [hi] at h; contradiction
    | succ n =>
      rw [hi] at h
      exact ⟨n, h⟩

def event (s : SetTheorySentence) (k : Nat) : Bool :=
  candidate s k || candidate (∼s) k

def shapeCandidate (s : SetTheorySentence) (k : Nat) : Bool :=
  Shape.acceptsShape s (Counter.wordAt (k+1))

theorem shapeCandidate_iff (s : SetTheorySentence) : (∃ k, shapeCandidate s k = true) ↔ Proves s := by
  unfold Proves
  rw [← Shape.accepts_iff_provable]
  constructor
  · rintro ⟨k, h⟩
    exact ⟨_, h⟩
  · rintro ⟨w, h⟩
    rw [← Counter.wordAt_index w] at h
    cases hi : Counter.index w with
    | zero => rw [hi] at h; contradiction
    | succ n => rw [hi] at h; exact ⟨n, h⟩

def StopsFrom {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n))
    (c : Cfg (Fin 2) (Fin n)) : Prop := ∃ t, m.multiStep c t = none

def RepeatsFrom {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n))
    (a : Cfg (Fin 2) (Fin n)) : Prop :=
  ∃ t u c, t < u ∧ m.multiStep a t = some c ∧ m.multiStep a u = some c

abbrev Stops {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n)) :=
  StopsFrom m (Machine.init [])

abbrev Repeats {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n)) :=
  RepeatsFrom m (Machine.init [])

/-- At the first candidate admitting a certificate, a halting proof must make
the machine enter a finite cycle. A nonhalting proof must make it halt.
The halting proof wins a tie. Both outputs are witnessed by finite traces. -/
def Race {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n)) : Prop :=
  ∀ k, (∀ j < k, event (halts m) j = false) → event (halts m) k = true →
    if candidate (halts m) k then Repeats m else Stops m

/-- The verifier's local contract at each candidate. A rejection restores
the candidate for the counter. An accepted proof gives a finite trace. -/
def ChecksAt (v : Counter.Verifier) : Prop :=
  let m := Counter.machine v
  ∀ k, let word := Counter.wordAt (k+1)
       let c := Counter.atWord 5 word
       if candidate (halts m) k then RepeatsFrom m c
       else if candidate (∼halts m) k then StopsFrom m c
       else m.Reaches c (Counter.atWord 0 word)

private theorem reach_time {n : Nat} [NeZero n] {m : Machine (Fin 2) (Fin n)}
    {a b : Cfg (Fin 2) (Fin n)} (h : m.Reaches a b) : ∃ t, m.multiStep a t = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hb ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t+1, ?_⟩
    rw [Machine.multiStep_succ, ht]
    exact hb

private theorem trace_after {n : Nat} [NeZero n] {m : Machine (Fin 2) (Fin n)}
    {a b : Cfg (Fin 2) (Fin n)} {t : Nat} (ht : m.multiStep a t = some b) (k : Nat) :
    m.multiStep a (t+k) = m.multiStep b k := by
  induction k with
  | zero => simpa using ht
  | succ k ih => rw [Nat.add_succ, Machine.multiStep_succ, Machine.multiStep_succ, ih]

theorem race_of_checks (v : Counter.Verifier) (checked : ChecksAt v) : Race (Counter.machine v) := by
  let m := Counter.machine v
  intro k before found
  have returns (j : Nat) (hj : j < k) := before j hj
  have reached := Counter.enter_word v k (fun j hj => by
    have pred := returns j hj
    change (candidate (halts m) j || candidate (∼halts m) j) = false at pred
    obtain ⟨hp, hn⟩ := Bool.or_eq_false_iff.mp pred
    simpa [m, hp, hn] using checked j)
  obtain ⟨start, hs⟩ := reach_time reached
  change (if candidate (halts m) k then Repeats m else Stops m)
  cases hp : candidate (halts m) k with
  | true =>
    simp only [if_true]
    have cycle : RepeatsFrom m (Counter.atWord 5 (Counter.wordAt (k+1))) := by
      simpa [m, hp] using checked k
    obtain ⟨t, u, c, lt, ht, hu⟩ := cycle
    exact ⟨start+t, start+u, c, by omega, (trace_after hs t).trans ht, (trace_after hs u).trans hu⟩
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have hn : candidate (∼halts m) k = true := by simpa [event, m, hp] using found
    have stop : StopsFrom m (Counter.atWord 5 (Counter.wordAt (k+1))) := by
      simpa [m, hp, hn] using checked k
    obtain ⟨t, ht⟩ := stop
    exact ⟨start+t, (trace_after hs t).trans ht⟩

/-- Reflection for two kinds of finite computation certificates in the
particular first-order set-theoretic encoding used in the problem. -/
def ReflectsTraces {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n)) : Prop :=
  (Stops m → Proves (halts m)) ∧ (Repeats m → Proves (∼halts m))

theorem race_independent {n : Nat} [NeZero n] (m : Machine (Fin 2) (Fin n))
    (consistent : ¬ Entailment.Provable 𝗭𝗙𝗖 (⊥ : SetTheorySentence))
    (race : Race m) (reflects : ReflectsTraces m) :
    𝗭𝗙𝗖 ⊬ halts m ∧ 𝗭𝗙𝗖 ⊬ ∼halts m := by
  have noEvent : ¬ ∃ k, event (halts m) k = true := by
    intro ex
    let k := Nat.find ex
    have found : event (halts m) k = true := Nat.find_spec ex
    have before : ∀ j < k, event (halts m) j = false := by
      intro j hj
      exact Bool.eq_false_iff.mpr (Nat.find_min ex hj)
    have output := race k before found
    cases h : candidate (halts m) k with
    | true =>
      have hp := (candidate_iff _).mp ⟨k, h⟩
      have hn := reflects.2 (by simpa [h] using output)
      exact consistent (explosion hp hn ⊥)
    | false =>
      have hn := (candidate_iff (∼halts m)).mp ⟨k, by simpa [event, h] using found⟩
      have hp := reflects.1 (by simpa [h] using output)
      exact consistent (explosion hp hn ⊥)
  constructor
  · intro hp
    obtain ⟨k, h⟩ := (candidate_iff _).mpr hp
    exact noEvent ⟨k, by simp [event, h]⟩
  · intro hn
    obtain ⟨k, h⟩ := (candidate_iff _).mpr hn
    exact noEvent ⟨k, by simp [event, h]⟩

/-- This construction suffices for the pinned target. In the inconsistent
case every sentence has a proof and the natural-number infimum is zero. -/
theorem bound_of_direct_search
    (implementation : (¬ Entailment.Provable 𝗭𝗙𝗖 (⊥ : SetTheorySentence)) →
      ∃ v : Counter.Verifier, Race (Counter.machine v) ∧ ReflectsTraces (Counter.machine v)) :
    type_of% @_root_.Constant14.c14_le_20 := by
  classical
  let S : Set Nat := {n | ∃ _ : NeZero n, ∃ m : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ halts m ∧ 𝗭𝗙𝗖 ⊬ ∼halts m}
  change sInf S ≤ 20
  by_cases bad : Entailment.Provable 𝗭𝗙𝗖 (⊥ : SetTheorySentence)
  · have he : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro n ⟨_, m, hp, _⟩
      exact hp (explosion bad proves_top _)
    simp [he]
  · obtain ⟨v, h, r⟩ := implementation bad
    exact Nat.sInf_le (s := S) ⟨inferInstance, Counter.machine v, race_independent _ bad h r⟩

/-- The version with the literal prefix decoder and seven remaining states. -/
theorem bound_of_packed_search
    (implementation : (¬ Entailment.Provable 𝗭𝗙𝗖 (⊥ : SetTheorySentence)) →
      ∃ core : Counter.Core, ChecksAt (Counter.dispatch core) ∧
        ReflectsTraces (Counter.machine (Counter.dispatch core))) : type_of% @_root_.Constant14.c14_le_20 := by
  apply bound_of_direct_search
  intro consistent
  obtain ⟨core, h, r⟩ := implementation consistent
  exact ⟨Counter.dispatch core, race_of_checks _ h, r⟩

/-- A smaller verifier searches only for a proof of its own nonhalting.
At state 5 it either halts on that certificate or returns the word intact. -/
def ChecksNegative (v : Counter.Verifier) : Prop :=
  let m := Counter.machine v
  ∀ k, let w := Counter.wordAt (k+1)
       if shapeCandidate (∼halts m) k then StopsFrom m (Counter.atWord 5 w)
       else m.Reaches (Counter.atWord 5 w) (Counter.atWord 0 w)

private theorem runs_forever_of_returns (v : Counter.Verifier)
    (returns : ∀ k, (Counter.machine v).Reaches (Counter.atWord 5 (Counter.wordAt (k+1)))
      (Counter.atWord 0 (Counter.wordAt (k+1)))) : ¬ Stops (Counter.machine v) := by
  let m := Counter.machine v
  have lives (n : Nat) : ∃ t ≥ n, m.multiStep (Machine.init []) t = some (Counter.atWord 0 (Counter.wordAt n)) := by
    induction n with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ n ih =>
      obtain ⟨t, lt, ht⟩ := ih
      have increment := Counter.increment_reaches v (Counter.wordAt n)
      rw [← Counter.wordAt_succ] at increment
      obtain ⟨u, hu⟩ := reach_time increment
      obtain ⟨r, hr⟩ := reach_time (returns n)
      have pos : 0 < r := by
        cases r with
        | zero =>
          have same := congrArg (Option.map Cfg.q) hr
          exact False.elim ((by decide : some (some (5 : Fin 20)) ≠ some (some 0)) same)
        | succ => omega
      exact ⟨t+(u+r), by omega, (trace_after ht (u+r)).trans ((trace_after hu r).trans hr)⟩
  rintro ⟨n, hn⟩
  obtain ⟨t, ge, ht⟩ := lives n
  have stopped := Machine.multiStep_eq_none_mono hn ge
  rw [ht] at stopped
  contradiction

theorem negative_search_spec (v : Counter.Verifier) (checked : ChecksNegative v) :
    Stops (Counter.machine v) ↔ Proves (∼halts (Counter.machine v)) := by
  let m := Counter.machine v
  constructor
  · intro hs
    by_contra hn
    apply runs_forever_of_returns v _ hs
    intro k
    have neg : shapeCandidate (∼halts m) k = false :=
      Bool.eq_false_iff.mpr (fun h => hn ((shapeCandidate_iff _).mp ⟨k,h⟩))
    simpa [m, neg] using checked k
  · intro hn
    have ex := (shapeCandidate_iff _).mpr hn
    let k := Nat.find ex
    have ok : shapeCandidate (∼halts m) k = true := Nat.find_spec ex
    have reached := Counter.enter_word v k (fun j hj => by
      have neg : shapeCandidate (∼halts m) j = false := Bool.eq_false_iff.mpr (Nat.find_min ex hj)
      simpa [m, neg] using checked j)
    obtain ⟨t, ht⟩ := reach_time reached
    have stop : StopsFrom m (Counter.atWord 5 (Counter.wordAt (k+1))) := by simpa [m, ok] using checked k
    obtain ⟨u, hu⟩ := stop
    exact ⟨t+u, (trace_after ht u).trans hu⟩

theorem independent_of_negative_search (v : Counter.Verifier) (checked : ChecksNegative v)
    (consistent : ¬ Proves ⊥)
    (calibration : Stops (Counter.machine v) ↔ Proves (halts (Counter.machine v))) :
    𝗭𝗙𝗖 ⊬ halts (Counter.machine v) ∧ 𝗭𝗙𝗖 ⊬ ∼halts (Counter.machine v) := by
  have spec := negative_search_spec v checked
  have hn : ¬ Proves (∼halts (Counter.machine v)) :=
    fun h => consistent (explosion (calibration.mp (spec.mpr h)) h ⊥)
  exact ⟨fun h => hn (spec.mp (calibration.mpr h)), hn⟩

end Constant14.DirectSearch


/-! A binary proof-search front end with two adjacent copies of each data bit.
The scanner only reads. A mismatch returns the original input to the counter.
A match leaves the head on the last data cell, with both copies available. -/

namespace Constant14.PairedSearch

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory DirectSearch

def twins : List Bool → List Bool
  | [] => []
  | b :: w => b :: b :: twins w

def common : List Bool → Option (List Bool)
  | [] => some []
  | [_] => none
  | a :: b :: w => if a = b then (common w).map (a :: ·) else none

@[simp] theorem common_twins (w : List Bool) : common (twins w) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [twins, common, ih]

theorem common_exact : ∀ w u, common w = some u → w = twins u
  | [], u, h => by obtain rfl : [] = u := Option.some.inj h; rfl
  | [_], _, h => by contradiction
  | a :: b :: w, u, h => by
    by_cases ab : a = b
    · subst b
      cases hw : common w with
      | none => simp [common, hw] at h
      | some p =>
        have hu : a :: p = u := by simpa [common, hw] using h
        subst u
        rw [common_exact w p hw]
        rfl
    · simp [common, ab] at h

/-- A column header records which fields have a next bit. An unequal header
keeps every remaining bit in the longer field. -/
def fields : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: u, [] => true :: false :: a :: u
  | [], b :: v => false :: true :: b :: v
  | a :: u, b :: v => true :: true :: a :: b :: fields u v

theorem fields_match : ∀ u v, (common (fields u v)).isSome = true ↔ u = v
  | [], [] => by simp [fields, common]
  | _ :: _, [] => by simp [fields, common]
  | [], _ :: _ => by simp [fields, common]
  | a :: u, b :: v => by
    by_cases ab : a = b
    · subst b
      simpa [fields, common] using fields_match u v
    · simp [fields, common, ab]

def formulaBits (p : Proposition ℒₛₑₜ) : List Bool := Shape.code (Shape.fromTree (quoteFormula p))

theorem formulaBits_injective : Function.Injective formulaBits := by
  intro p q h
  let f := fun (r : Proposition ℒₛₑₜ) => Shape.fromTree (quoteFormula r)
  have parse (r : Proposition ℒₛₑₜ) :
      Shape.run (formulaBits r) [] = some [f r] := by
    simpa [formulaBits, f, Shape.run] using Shape.run_code (f r) [] []
  have eq := (parse p).symm.trans ((congrArg (fun w => Shape.run w []) h).trans (parse q))
  have same : f p = f q := by simpa using eq
  simpa [f, Shape.tree_roundtrip] using congrArg (fun t => formula 0 (Shape.value t)) same

/-- A successful equality check licenses an actual cut with arbitrary formulas
and arbitrary contexts in the sequent calculus used by the problem. -/
theorem checked_cut {p q : Proposition ℒₛₑₜ} {g d : Sequent ℒₛₑₜ}
    (equal : (common (fields (formulaBits p) (formulaBits q))).isSome = true)
    (left : Derivation (g + ⦃p⦄)) (right : Derivation (d + ⦃∼q⦄)) :
    Nonempty (Derivation (g + d)) := by
  obtain rfl := formulaBits_injective ((fields_match _ _).mp equal)
  exact ⟨.cut left right⟩

abbrev Backend := Fin 6 → Fin 2 → Counter.Action

private def go (b : Fin 2) (d : Dir) (q : Fin 20) : Counter.Action := some (some q, ⟨b, d⟩)

/-- Global states 5–10 compare one pair. States 11–13 rewind a rejected
word. Global states 14–19 belong to the proof verifier. -/
def frontend (backend : Backend) : Counter.Verifier := fun q b =>
  if h : q.val < 9 then
    match q.val with
    | 0 => if b = 0 then go b .left 14 else go b .right 6
    | 1 => go b .right (if b = 0 then 7 else 8)
    | 2 => if b = 0 then go b .left 11 else go b .right 9
    | 3 => if b = 0 then go b .left 11 else go b .right 10
    | 4 => if b = 0 then go b .right 5 else go b .left 12
    | 5 => if b = 1 then go b .right 5 else go b .left 12
    | 6 => go b .left 12
    | 7 => if b = 0 then go b .right 13 else go b .left 11
    | _ => go b .right 0
  else backend ⟨q.val - 9, by omega⟩ b

abbrev machine (b : Backend) := Counter.machine (frontend b)

private def trail : List Bool → List (Fin 2)
  | [] => []
  | a :: as => (if a then 1 else 0) :: 1 :: trail as

private def tapeAt (prev rest : List Bool) := Tape.mk₂ (trail prev) (Counter.pack rest)
private def atTape (q : Fin 20) (t : Tape (Fin 2)) : Cfg (Fin 2) (Fin 20) := ⟨some q, t⟩

private theorem move_back (a : Bool) (prev rest : List Bool) :
    ((tapeAt (a :: prev) rest).move .left).move .left = tapeAt prev (a :: rest) := by
  cases a <;> simp [tapeAt, trail, Counter.pack, Tape.mk₂, Tape.move_left_mk']

/-- The head is on the last data cell. The word is still intact. -/
def handoff (w : List Bool) := atTape 14 ((tapeAt w.reverse []).move .left)

private theorem of_time {n : Nat} {B : Backend} {x y : Cfg (Fin 2) (Fin 20)}
    (h : (machine B).multiStep x n = some y) : (machine B).Reaches x y := by
  induction n generalizing y with
  | zero => have e := Option.some.inj h; subst y; exact .refl
  | succ n ih =>
    rw [Machine.multiStep_succ] at h
    cases hn : (machine B).multiStep x n with
    | none => simp [hn] at h
    | some c => exact (ih hn).tail (by simpa [hn] using h)

private theorem rewind (B : Backend) (prev rest : List Bool) :
    (machine B).Reaches (atTape 11 ((tapeAt prev rest).move .left))
      (Counter.atWord 0 (prev.reverse ++ rest)) := by
  induction prev generalizing rest with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    apply of_time (n := 3)
    have blank : ListBlank.mk ([0,0] : List (Fin 2)) = ListBlank.mk [] :=
      Quotient.sound (Or.inr ⟨2, rfl⟩)
    change some (atTape 0 (Tape.mk₂ [0,0] (Counter.pack rest))) = _
    simp only [atTape, Counter.atWord, Tape.mk₁, Tape.mk₂, blank]
  | cons a prev ih =>
    have skip : (machine B).Reaches (atTape 11 ((tapeAt (a :: prev) rest).move .left))
        (atTape 11 ((tapeAt prev (a :: rest)).move .left)) := by
      apply of_time (n := 2)
      rw [← move_back a prev rest]
      cases a <;> rfl
    simpa only [Machine.Reaches, List.reverse_cons, List.append_assoc, List.singleton_append] using
      skip.trans (ih (a :: rest))

private theorem scan (B : Backend) (prev rest : List Bool) :
    (machine B).Reaches (atTape 5 (tapeAt prev rest))
      (if (common rest).isSome then handoff (prev.reverse ++ rest)
       else Counter.atWord 0 (prev.reverse ++ rest)) := by
  match rest with
  | [] =>
    simp only [common, Option.isSome_some, if_true, List.append_nil, handoff, List.reverse_reverse]
    apply of_time (n := 1)
    rfl
  | [a] =>
    simp only [common, Option.isSome_none, Bool.false_eq_true, if_false]
    have step : (machine B).Reaches (atTape 5 (tapeAt prev [a]))
        (atTape 11 ((tapeAt (a :: prev) []).move .left)) := by
      apply of_time (n := 3)
      cases a <;> rfl
    simpa [Machine.Reaches] using step.trans (rewind B (a :: prev) [])
  | a :: b :: w =>
    by_cases ab : a = b
    · subst b
      have step : (machine B).Reaches (atTape 5 (tapeAt prev (a :: a :: w)))
          (atTape 5 (tapeAt (a :: a :: prev) w)) := by
        apply of_time (n := 4)
        cases a <;> rfl
      simpa [Machine.Reaches, common, List.append_assoc] using step.trans (scan B (a :: a :: prev) w)
    · have step : (machine B).Reaches (atTape 5 (tapeAt prev (a :: b :: w)))
          (atTape 11 ((tapeAt (a :: prev) (b :: w)).move .left)) := by
        apply of_time (n := 5)
        cases a <;> cases b <;> first | rfl | contradiction
      simpa [Machine.Reaches, common, ab, List.append_assoc] using step.trans (rewind B (a :: prev) (b :: w))
termination_by rest.length

theorem frontend_correct (B : Backend) (w : List Bool) :
    (machine B).Reaches (Counter.atWord 5 w)
      (if (common w).isSome then handoff w else Counter.atWord 0 w) := by
  change (machine B).Reaches (atTape 5 (tapeAt [] w)) _
  simpa only [List.reverse_nil, List.nil_append] using scan B [] w

/-- Only the six remaining rows may be supplied here. They are called on
a matching pair of proof words. Every mismatched input has already returned. -/
def ChecksProof (B : Backend) : Prop :=
  ∀ p : List Bool, p ≠ [] →
    if Shape.acceptsShape (∼halts (machine B)) p then
      StopsFrom (machine B) (handoff (twins p))
    else (machine B).Reaches (handoff (twins p)) (Counter.atWord 0 (twins p))

private def acceptsInput (s : SetTheorySentence) (w : List Bool) :=
  (common w).any (Shape.acceptsShape s)

private theorem hit_iff (s : SetTheorySentence) :
    (∃ k, acceptsInput s (Counter.wordAt (k+1)) = true) ↔ Entailment.Provable 𝗭𝗙𝗖 s := by
  rw [← Shape.accepts_iff_provable]
  constructor
  · rintro ⟨k,h⟩
    cases e : common (Counter.wordAt (k+1)) with
    | none => simp [acceptsInput, e] at h
    | some p => exact ⟨p, by simpa [acceptsInput, e] using h⟩
  · rintro ⟨p,h⟩
    have ok : acceptsInput s (twins p) = true := by simp [acceptsInput,h]
    rw [← Counter.wordAt_index (twins p)] at ok
    cases e : Counter.index (twins p) with
    | zero => rw [e] at ok; contradiction
    | succ n => exact ⟨n, e ▸ ok⟩

private theorem time_of_reach {B : Backend} {x y : Cfg (Fin 2) (Fin 20)}
    (h : (machine B).Reaches x y) : ∃ t, (machine B).multiStep x t = some y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ last ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t+1, by rw [Machine.multiStep_succ, ht]; exact last⟩

private theorem after_steps {B : Backend} {x y : Cfg (Fin 2) (Fin 20)} {t}
    (ht : (machine B).multiStep x t = some y) (k : Nat) :
    (machine B).multiStep x (t+k) = (machine B).multiStep y k := by
  induction k with
  | zero => simpa using ht
  | succ k ih => rw [Nat.add_succ, Machine.multiStep_succ, Machine.multiStep_succ, ih]

private theorem local_check (B : Backend) (checked : ChecksProof B) (k : Nat) :
    let w := Counter.wordAt (k+1)
    if acceptsInput (∼halts (machine B)) w then StopsFrom (machine B) (Counter.atWord 5 w)
    else (machine B).Reaches (Counter.atWord 5 w) (Counter.atWord 0 w) := by
  dsimp only
  let w := Counter.wordAt (k+1)
  have front := frontend_correct B w
  cases hw : common w with
  | none => simpa [w, acceptsInput, hw, show common (Counter.wordAt (k+1)) = none from hw]
              using front
  | some p =>
    have wt := common_exact w p hw
    have pn : p ≠ [] := by
      rintro rfl
      have idx := Counter.index_wordAt (k+1)
      change Counter.index w = _ at idx
      rw [wt] at idx
      change 0 = k + 1 at idx
      omega
    have visit : (machine B).Reaches (Counter.atWord 5 w) (handoff (twins p)) := by
      simpa [hw, ← wt] using front
    change if acceptsInput _ w then _ else _
    simp only [acceptsInput, hw, Option.any_some]
    have last := checked p pn
    cases hp : Shape.acceptsShape (∼halts (machine B)) p with
    | false => simpa [Machine.Reaches, hp, ← wt, w] using visit.trans (by simpa [hp] using last :
          (machine B).Reaches (handoff (twins p)) (Counter.atWord 0 (twins p)))
    | true =>
      obtain ⟨t,ht⟩ := time_of_reach visit
      obtain ⟨u,hu⟩ : StopsFrom (machine B) (handoff (twins p)) := by simpa [hp] using last
      exact ⟨t+u, (after_steps ht u).trans hu⟩

private theorem forever_of_returns (B : Backend)
    (returns : ∀ k, (machine B).Reaches (Counter.atWord 5 (Counter.wordAt (k+1)))
      (Counter.atWord 0 (Counter.wordAt (k+1)))) : ¬ Stops (machine B) := by
  have alive (n : Nat) : ∃ t ≥ n, (machine B).multiStep (Machine.init []) t =
      some (Counter.atWord 0 (Counter.wordAt n)) := by
    induction n with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ n ih =>
      obtain ⟨t, ge, ht⟩ := ih
      have inc := Counter.increment_reaches (frontend B) (Counter.wordAt n)
      rw [← Counter.wordAt_succ] at inc
      obtain ⟨u,hu⟩ := time_of_reach inc
      obtain ⟨r,hr⟩ := time_of_reach (returns n)
      have pos : 0 < r := by
        cases r with
        | zero =>
          exact False.elim ((by decide : some (some (5 : Fin 20)) ≠ some (some 0))
            (congrArg (Option.map Cfg.q) hr))
        | succ => omega
      exact ⟨t+(u+r), by omega, (after_steps ht (u+r)).trans ((after_steps hu r).trans hr)⟩
  rintro ⟨n,hn⟩
  obtain ⟨t,ge,ht⟩ := alive n
  rw [Machine.multiStep_eq_none_mono hn ge] at ht
  contradiction

theorem backend_independent (B : Backend) (checked : ChecksProof B) :
    𝗭𝗙𝗖 ⊬ halts (machine B) ∧ 𝗭𝗙𝗖 ⊬ ∼halts (machine B) := by
  let hit k := acceptsInput (∼halts (machine B)) (Counter.wordAt (k+1))
  have localSpec := local_check B checked
  have noNeg : ¬ Entailment.Provable 𝗭𝗙𝗖 (∼halts (machine B)) := by
    intro hn
    have ex : ∃ k, hit k = true := (hit_iff _).mpr hn
    let k := Nat.find ex
    have found : hit k = true := Nat.find_spec ex
    have enter := Counter.enter_word (frontend B) k (fun j hj => by
      have early : hit j = false := Bool.eq_false_iff.mpr (Nat.find_min ex hj)
      change acceptsInput _ _ = false at early
      simpa [early] using localSpec j)
    obtain ⟨t,ht⟩ := time_of_reach enter
    obtain ⟨u,hu⟩ : StopsFrom (machine B) (Counter.atWord 5 (Counter.wordAt (k+1))) := by
      change acceptsInput _ _ = true at found
      simpa [found] using localSpec k
    have hp := (DeskHalting.stops_iff_provable _).mp ⟨t+u, (after_steps ht u).trans hu⟩
    exact (OMA.R_Constant14_c14_ge_4_R1.ev_neg _ _ _).mp
      (OMA.R_Constant14_c14_ge_4_R1.sound_theory OMA.R_Constant14_c14_ge_4_R1.zfsetModel hn)
      (OMA.R_Constant14_c14_ge_4_R1.sound_theory OMA.R_Constant14_c14_ge_4_R1.zfsetModel hp)
  refine ⟨fun hp => forever_of_returns B ?_ ((DeskHalting.stops_iff_provable _).mpr hp), noNeg⟩
  intro k
  have absent : hit k = false := Bool.eq_false_iff.mpr (fun hk => noNeg ((hit_iff _).mp ⟨k,hk⟩))
  change acceptsInput _ _ = false at absent
  simpa [absent] using localSpec k

theorem bound_of_backend (h : ∃ B : Backend, ChecksProof B) : type_of% @_root_.Constant14.c14_le_20 := by
  obtain ⟨B,hB⟩ := h
  exact Nat.sInf_le (s := {n : Nat | ∃ _ : NeZero n, ∃ m : Machine (Fin 2) (Fin n),
      𝗭𝗙𝗖 ⊬ halts m ∧ 𝗭𝗙𝗖 ⊬ ∼halts m}) ⟨inferInstance, machine B, backend_independent B hB⟩

private def stackWord : List Shape.Form → List Bool
  | [] => []
  | f :: s => stackWord s ++ Shape.code f

private theorem parse_preserves : ∀ w s t, Shape.run w s = some t →
    stackWord t = stackWord s ++ w
  | [], s, _, h => by obtain rfl := Option.some.inj h; simp
  | false :: w, s, t, h => by
    simpa [stackWord, Shape.code, List.append_assoc] using
      parse_preserves w (.leaf :: s) t h
  | true :: _, [], _, h => by contradiction
  | true :: _, [_], _, h => by contradiction
  | true :: w, b :: a :: s, t, h => by
    simpa [stackWord, Shape.code, List.append_assoc] using
      parse_preserves w (.fork a b :: s) t h

/-- Two final joins are necessary for every accepted proof. The outer join
separates the axiom list from the derivation. The derivation itself has a join. -/
theorem proof_suffix (s : SetTheorySentence) (w : List Bool) (ok : Shape.acceptsShape s w = true) :
    ∃ pre, w = pre ++ [true,true] := by
  unfold Shape.acceptsShape at ok
  cases parsed : Shape.run w [] with
  | none => simp [parsed] at ok
  | some fs =>
    cases fs with
    | nil => simp [parsed] at ok
    | cons f fs =>
      cases fs with
      | cons => simp [parsed] at ok
      | nil =>
        have code : Shape.code f = w := by simpa [stackWord] using parse_preserves w [] [f] parsed
        have acc : DirectSearch.accepts s (Shape.value f) = true := by simpa [parsed] using ok
        cases f with
        | leaf => contradiction
        | fork l r =>
          cases l with
          | leaf => contradiction
          | fork x a =>
            cases r with
            | leaf => contradiction
            | fork y z =>
              refine ⟨Shape.code (.fork x a) ++ (Shape.code y ++ Shape.code z), ?_⟩
              rw [← code]
              simp [Shape.code,List.append_assoc]

abbrev LastRow := Fin 2 → Counter.Action

/-- States 14–18 check the two final joins. A failed suffix reuses the
rewind of the comparison scan. State 19 starts over a marker on success. -/
def suffixBackend (last : LastRow) : Backend := fun q b =>
  match q.val with
  | 0 => go b .left (if b = 1 then 15 else 12)
  | 1 => go b .left 16
  | 2 => go b .left 17
  | 3 => go b .left 18
  | 4 => go b .left (if b = 1 then 19 else 12)
  | _ => last b

def suffixOK (p : List Bool) : Bool :=
  match p.reverse with
  | true :: true :: _ => true
  | _ => false

theorem proof_suffix_ok {s : SetTheorySentence} {p : List Bool}
    (ok : Shape.acceptsShape s p = true) : suffixOK p = true := by
  obtain ⟨pre,rfl⟩ := proof_suffix s p ok
  simp [suffixOK]

private theorem twins_reverse (w : List Bool) : (twins w).reverse = twins w.reverse := by
  have append (u v : List Bool) : twins (u ++ v) = twins u ++ twins v := by
    induction u with
    | nil => rfl
    | cons a u ih => simp [twins, ih]
  induction w with
  | nil => rfl
  | cons a w ih => simp [twins, List.reverse_cons, ih, append, List.append_assoc]

private theorem copy_rewind (B : Backend) (q : Fin 20) (prev rest : List Bool)
    (same : let t := (tapeAt prev rest).move .left
      (machine B).step (atTape q t) = (machine B).step (atTape 11 t)) :
    (machine B).Reaches (atTape q ((tapeAt prev rest).move .left))
      (Counter.atWord 0 (prev.reverse ++ rest)) := by
  rcases (rewind B prev rest).cases_head with eq | ⟨next, first, remaining⟩
  · exact False.elim ((by decide : some (11 : Fin 20) ≠ some 0) (congrArg Cfg.q eq))
  · exact Relation.ReflTransGen.head (by rw [same]; exact first :
        (machine B).step _ = some next) remaining

/-- The head is on the marker immediately left of the second-to-last
logical bit's second copy. -/
def decisionPoint (p : List Bool) : Cfg (Fin 2) (Fin 20) :=
  atTape 19 ((Tape.move .left)^[5] (handoff (twins p)).tape)

theorem suffix_filter (last : LastRow) (p : List Bool) :
    let B := suffixBackend last
    (machine B).Reaches (handoff (twins p))
      (if suffixOK p then decisionPoint p else Counter.atWord 0 (twins p)) := by
  dsimp only
  let B := suffixBackend last
  unfold suffixOK decisionPoint handoff
  rw [twins_reverse]
  generalize revEq : p.reverse = rev
  have pp : p = rev.reverse := by rw [← revEq, List.reverse_reverse]
  simp only [pp, ← twins_reverse]
  cases rev with
  | nil =>
    exact copy_rewind B 14 [] [] rfl
  | cons a rev =>
    cases a with
    | false =>
      simpa [twins] using copy_rewind B 14 (false :: false :: twins rev) [] rfl
    | true =>
      have cross :
          (machine B).Reaches (atTape 14 ((tapeAt (twins (true :: rev)) []).move .left))
            (atTape 18 ((tapeAt (twins rev) [true,true]).move .left)) := by
        apply of_time (n := 4)
        rw [← move_back true (twins rev) [true], ← move_back true (true :: twins rev) []]
        rfl
      cases rev with
      | nil =>
        exact cross.trans (copy_rewind B 18 [] [true,true] rfl)
      | cons b rev =>
        cases b with
        | false =>
          simpa [Machine.Reaches, twins, List.append_assoc] using
            cross.trans (copy_rewind B 18 (false :: false :: twins rev) [true,true] rfl)
        | true =>
          apply of_time (n := 5)
          rfl

/-- Only inputs with two final joins reach this row. Both copies remain on
the tape for any computation the final row starts. -/
def ChecksLast (last : LastRow) : Prop :=
  ∀ p, suffixOK p = true →
    if Shape.acceptsShape (∼halts (machine (suffixBackend last))) p then
      StopsFrom (machine (suffixBackend last)) (decisionPoint p)
    else (machine (suffixBackend last)).Reaches (decisionPoint p) (Counter.atWord 0 (twins p))

theorem checks_of_last (last : LastRow) (h : ChecksLast last) : ChecksProof (suffixBackend last) := by
  intro p _
  have scan := suffix_filter last p
  by_cases seen : suffixOK p = true
  · simp only [seen, if_true] at scan
    have tail := h p seen
    cases good : Shape.acceptsShape (∼halts (machine (suffixBackend last))) p with
    | false =>
      apply scan.trans
      simpa [good, Machine.Reaches] using tail
    | true =>
      obtain ⟨t,ht⟩ := time_of_reach scan
      obtain ⟨u,hu⟩ : StopsFrom _ (decisionPoint p) := by simpa [good] using tail
      exact ⟨t+u, (after_steps ht u).trans hu⟩
  · have reject : Shape.acceptsShape (∼halts (machine (suffixBackend last))) p = false :=
      Bool.eq_false_iff.mpr (fun accepted => seen (proof_suffix_ok accepted))
    simpa [seen, reject] using scan

theorem bound_of_last (last : LastRow) (h : ChecksLast last) : type_of% @_root_.Constant14.c14_le_20 :=
  bound_of_backend ⟨suffixBackend last, checks_of_last last h⟩

def returnRow (a : Fin 2) : Counter.Action :=
  if a = 0 then none else go 1 .left 18

/-- An alternative uses the final row to erase a marker and transfers
control to the first-bit reader. A zero at this row stops the machine. -/
def markRow (a : Fin 2) : Counter.Action :=
  if a = 0 then none else go 0 .right 6

#print axioms frontend_correct
#print axioms checked_cut
#print axioms proof_suffix
#print axioms suffix_filter
#print axioms bound_of_last

end Constant14.PairedSearch


/-! A moving tape pattern for the marker-erasing 20-state candidate.
The finite execution below cannot read to the left of its supplied window.
This makes the period valid for every possible finite tape prefix. -/

namespace Constant14.PairedSearch.Drift

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory DirectSearch

def markerMachine := machine (suffixBackend (fun a =>
  if a = 0 then none else some (some 6, ⟨0, .right⟩)))

private structure Frame where
  q : Fin 20
  left : List (Fin 2)
  bit : Fin 2
  right : List (Fin 2)
  deriving DecidableEq

private def view (stash : List (Fin 2)) (f : Frame) : Cfg (Fin 2) (Fin 20) :=
  ⟨some f.q, ⟨f.bit, ListBlank.mk (f.left ++ stash), ListBlank.mk f.right⟩⟩

private def push (a : Fin 2) (r : List (Fin 2)) :=
  if a = 0 ∧ r = [] then [] else a :: r

private theorem push_view (a : Fin 2) (r : List (Fin 2)) :
    ListBlank.mk (push a r) = (ListBlank.mk r).cons a := by
  unfold push
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List (Fin 2)))).symm
  · rfl

/-- Moving left off the checked window fails. Such a step would depend on the stash. -/
private def next (f : Frame) : Option Frame :=
  match markerMachine f.q f.bit with
  | some (some q, ⟨b, .right⟩) => some ⟨q, b :: f.left, f.right.headI, f.right.tail⟩
  | some (some q, ⟨b, .left⟩) =>
    match f.left with
    | [] => none
    | x :: l => some ⟨q, l, x, push b f.right⟩
  | _ => none

private theorem next_correct (l : List (Fin 2)) {f g : Frame} (ok : next f = some g) :
    markerMachine.step (view l f) = some (view l g) := by
  rcases f with ⟨q, ls, a, rs⟩
  cases h : markerMachine q a with
  | none => simp [next,h] at ok
  | some command =>
    rcases command with ⟨state,b,dir⟩
    cases state with
    | none => simp [next,h] at ok
    | some state =>
      cases dir with
      | right =>
        simp [next,h] at ok
        subst g
        simp [view,Machine.step,h,Tape.write,Tape.move]
      | left =>
        cases ls with
        | nil => simp [next,h] at ok
        | cons x xs =>
          simp [next,h] at ok
          subst g
          simp [view,Machine.step,h,Tape.write,Tape.move,push_view]

private def run (f : Frame) : Nat → Option Frame
  | 0 => some f
  | n+1 => (run f n).bind next

private theorem run_correct {f g : Frame} {n} (ok : run f n = some g) (l : List (Fin 2)) :
    markerMachine.multiStep (view l f) n = some (view l g) := by
  induction n generalizing g with
  | zero => obtain rfl := Option.some.inj ok; rfl
  | succ n ih =>
    cases h : run f n with
    | none => simp [run,h] at ok
    | some e =>
      rw [Machine.multiStep_succ, ih h]
      exact next_correct l (by simpa [run,h] using ok)

private def initial : Frame := ⟨0,[0,0],0,[]⟩
private def seed : Frame := ⟨5,[],1,List.replicate 7 1⟩
private def block : List (Fin 2) := [1,0,1,1]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem measured :
    run initial 644 = some {seed with left := [0,0]} ∧
    run seed 568 = some {seed with left := block} := by decide +kernel

private theorem at_start :
    markerMachine.multiStep (Machine.init []) 644 = some (view [0,0] seed) := by
  have blanks : ListBlank.mk ([0,0] : List (Fin 2)) = ListBlank.mk [] :=
    Quotient.sound (Or.inr ⟨2,rfl⟩)
  have e : view [] initial = Machine.init [] := by
    unfold view initial Machine.init Tape.mk₁ Tape.mk₂ Tape.mk'
    simp [blanks]
  rw [← e]
  exact run_correct measured.1 []

private theorem period (l : List (Fin 2)) :
    markerMachine.multiStep (view l seed) 568 = some (view (block ++ l) seed) :=
  run_correct measured.2 l

private theorem after {x y : Cfg (Fin 2) (Fin 20)} {t}
    (ok : markerMachine.multiStep x t = some y) (k : Nat) :
    markerMachine.multiStep x (t+k) = markerMachine.multiStep y k := by
  induction k with
  | zero => simpa using ok
  | succ k ih => rw [Nat.add_succ, Machine.multiStep_succ, Machine.multiStep_succ, ih]

/-- The run reaches state 5 at times 644 + 568*n. The head has eight
consecutive ones from its present position through position seven. -/
theorem recurring (n : Nat) : ∃ l, markerMachine.multiStep (Machine.init []) (644+568*n) =
    some (⟨some 5, ⟨1,ListBlank.mk l,ListBlank.mk (List.replicate 7 1)⟩⟩ : Cfg (Fin 2) (Fin 20)) := by
  change ∃ l, _ = some (view l seed)
  induction n with
  | zero => exact ⟨_, at_start⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨block ++ l, ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (after hl 568).trans (period l)

theorem never_halts : ¬ Stops markerMachine := by
  rintro ⟨t,ht⟩
  obtain ⟨l,hl⟩ := recurring t
  rw [Machine.multiStep_eq_none_mono ht (by omega : t ≤ 644+568*t)] at hl
  contradiction

theorem unprovable_halts : 𝗭𝗙𝗖 ⊬ halts markerMachine :=
  fun h => never_halts ((DeskHalting.stops_iff_provable _).mpr h)

theorem remaining (h : 𝗭𝗙𝗖 ⊬ ∼halts markerMachine) : type_of% @_root_.Constant14.c14_le_20 :=
  Nat.sInf_le (s := {n : Nat | ∃ _ : NeZero n, ∃ m : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ halts m ∧ 𝗭𝗙𝗖 ⊬ ∼halts m}) ⟨inferInstance, markerMachine, unprovable_halts, h⟩

#print axioms recurring
#print axioms never_halts
#print axioms unprovable_halts
#print axioms remaining

end Constant14.PairedSearch.Drift


-- Finite-automaton and model lemmas from proofs/Constant14.c14_ge_4.R1.H2.lean at 29169bbbf6802597858bd1bf80e32ec58956a6b1.
-- The desk credits KevinBigham and steveDOTdigital.

namespace BeaverBound

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev Key (n : ℕ) := Fin n × Symbol
abbrev MachineOf (n : ℕ) [NeZero n] := Machine Symbol (Fin n)

structure Move (n : ℕ) where
  state : Fin n
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Position (n : ℕ) where
  state : Fin n
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def start (n : ℕ) [NeZero n] : Position n := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  if a = 0 ∧ xs = [] then [] else a :: xs

def Position.move (c : Position n) (m : Move n) : Position n :=
  if m.left then ⟨m.state, c.ls.tail, c.ls.headI, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, c.rs.headI, c.rs.tail⟩

def Move.flip (m : Move n) : Move n := { m with left := !m.left }

def Position.flip (c : Position n) : Position n := ⟨c.state, c.rs, c.head, c.ls⟩

theorem flip_move (c : Position n) (m : Move n) :
    (c.move m).flip = c.flip.move m.flip := by
  cases m with
  | mk q a d => cases d <;> rfl

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
  · exact (ListBlank.cons_mk a xs).symm

def Position.view [NeZero n] (c : Position n) : Cfg Symbol (Fin n) :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start (n : ℕ) [NeZero n] : (start n).view = Machine.init [] := rfl

def Move.command (m : Move n) : Option (Option (Fin n) × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def ongoing [NeZero n] (M : MachineOf n) (k : Key n) : Option (Move n) :=
  match M k.1 k.2 with
  | some (some q, ⟨b, .left⟩) => some ⟨q, b, true⟩
  | some (some q, ⟨b, .right⟩) => some ⟨q, b, false⟩
  | _ => none

theorem ongoing_command [NeZero n] (M : MachineOf n) (k : Key n) (m : Move n)
    (h : ongoing M k = some m) : M k.1 k.2 = m.command := by
  rcases m with ⟨q, a, d⟩
  unfold ongoing at h
  split at h <;> simp_all [Move.command, Move.mk.injEq]

theorem step_move [NeZero n] (M : MachineOf n) (c : Position n) (m : Move n)
    (h : ongoing M (c.state, c.head) = some m) :
    M.step c.view = some (c.move m).view := by
  have he := ongoing_command M (c.state, c.head) m h
  change M c.state c.head = m.command at he
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push]

theorem step_stop [NeZero n] (M : MachineOf n) (c : Position n)
    (h : ongoing M (c.state, c.head) = none) : M.HaltsAfter c.view 1 := by
  unfold ongoing at h
  split at h
  all_goals try contradiction
  cases hc : M c.state c.head with
  | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
  | some pair =>
    obtain ⟨q, b, d⟩ := pair
    cases q with
    | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
    | some q => cases d <;> simp_all

theorem multi_succ_front [NeZero n] (M : MachineOf n) (c : Cfg Symbol (Fin n)) (k : ℕ) :
    M.multiStep c (k+1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

abbrev Program (n : ℕ) := List (Key n × Move n)

def Program.get : Program n → Key n → Option (Move n)
  | [], _ => none
  | (a, m) :: rest, k => if k = a then some m else Program.get rest k

def Program.flip (tb : Program n) : Program n := tb.map fun (k, m) => (k, m.flip)

theorem get_flip (tb : Program n) (k : Key n) : tb.flip.get k = (tb.get k).map Move.flip := by
  induction tb with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k', m⟩ := x
    by_cases h : k = k' <;> simp [Program.flip, Program.get, h] at ih ⊢
    exact ih


def Matches [NeZero n] (M : MachineOf n) (tb : Program n) : Prop :=
  ∀ k m, tb.get k = some m → ongoing M k = some m

theorem matches_empty [NeZero n] (M : MachineOf n) : Matches M [] := by
  intro k m h
  contradiction

theorem matches_add [NeZero n] {M : MachineOf n} {tb : Program n} {k : Key n} {m : Move n}
    (hm : Matches M tb) (h : ongoing M k = some m) : Matches M ((k, m) :: tb) := by
  intro k' m' hh
  by_cases e : k' = k
  · subst k'
    simp [Program.get] at hh
    simpa [← hh] using h
  · apply hm k' m'
    simpa [Program.get, e] using hh


end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

-- A DFA reads a left half-tape from the far end toward the head. Its initial
-- state is fixed by the blank symbol, so appending blank cells changes nothing.
structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

def TapeDFA.read (D : TapeDFA) (xs : List Symbol) : Fin D.size :=
  xs.foldr D.next 0

theorem TapeDFA.read_push (D : TapeDFA) (a : Symbol) (xs : List Symbol) :
    D.read (push a xs) = D.next a (D.read xs) := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact D.blank.symm
  · rfl

theorem TapeDFA.read_pop (D : TapeDFA) (xs : List Symbol) :
    D.next xs.headI (D.read xs.tail) = D.read xs := by
  cases xs
  · exact D.blank
  · rfl

-- Each NFA state records a control state and a left DFA state. The extra state
-- is accepting. The NFA reads the other half of the tape, starting at the head.
structure Certificate (n : ℕ) where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate n) := Option (Fin n × Fin cert.dfa.size)

def nodeId (cert : Certificate n) : Node cert → ℕ
  | none => n * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edge (cert : Certificate n) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  match p with
  | none => q.isNone
  | some _ => cert.edges.testBit ((2 * nodeId cert p + a.val) *
      (n * cert.dfa.size + 1) + nodeId cert q)

def Certificate.onBlank (cert : Certificate n) (p : Node cert) : Bool :=
  cert.blankReach.testBit (nodeId cert p)

def unpack (n val : ℕ) : Certificate n :=
  let extra := val / 2 % 8
  let size := extra + 1
  let dfaBase := size ^ (2 * size - 1)
  let payload := val / 16 / dfaBase
  let width := n * size + 1
  let initialBase := 2 ^ width
  ⟨val % 2 == 1, ⟨extra, val / 16 % dfaBase⟩, payload / initialBase, payload % initialBase⟩

def nodes (cert : Certificate n) : List (Node cert) :=
  none :: (List.finRange n).flatMap fun q =>
    (List.finRange cert.dfa.size).map fun l => some (q, l)

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

theorem allNodes {cert : Certificate n} {p : Node cert → Bool}
    (h : (nodes cert).all p = true) (a : Node cert) : p a = true := by
  refine (List.all_eq_true.mp h) a ?_
  rcases a with _ | ⟨q, l⟩
  · simp [nodes]
  · simp [nodes]

def checkBlank (cert : Certificate n) [NeZero n] : Bool :=
  cert.onBlank (some (0, 0)) && !cert.onBlank none &&
    (nodes cert).all (fun p => if cert.onBlank p then
      (nodes cert).all fun q => !cert.edge p 0 q || cert.onBlank q
    else true)

def checkAt (tb : Program n) (cert : Certificate n) (q : Fin n) (a : Symbol)
    (l : Fin cert.dfa.size) : Bool :=
  let p : Node cert := some (q, l)
  match tb.get (q, a) with
  | none => cert.edge p a none
  | some m =>
    if m.left then
      (List.finRange cert.dfa.size).all fun l' => (List.finRange 2).all fun a' =>
        if cert.dfa.next a' l' = l then
          (nodes cert).all fun s => if cert.edge (some (m.state, l')) a' s then
            (nodes cert).all fun t => !cert.edge s m.write t || cert.edge p a t
          else true
        else true
    else cert.edge p a (some (m.state, cert.dfa.next m.write l))

def checkMachine (tb : Program n) (cert : Certificate n) : Bool :=
  (List.finRange n).all fun q => (List.finRange 2).all fun a =>
    (List.finRange cert.dfa.size).all fun l => checkAt tb cert q a l


def checkCertificate [NeZero n] (tb : Program n) (val : ℕ) : Bool :=
  let C := unpack n val
  checkBlank C && checkMachine (if C.mirror then tb.flip else tb) C


end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

def firstMissing (tb : Program n) : ℕ → Position n → Option (Key n)
  | 0, _ => none
  | fuel + 1, c =>
    match tb.get (c.state, c.head) with
    | none => some (c.state, c.head)
    | some m => firstMissing tb fuel (c.move m)

theorem firstMissing_stops [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (fuel : ℕ) (c : Position n) {k : Key n}
    (h : firstMissing tb fuel c = some k) (halt : ongoing M k = none) : M.HaltsAfter c.view fuel := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases ht : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, ht] at h
      subst k
      exact Machine.multiStep_eq_none_mono (step_stop M c halt) (by omega)
    | some m =>
      have htail : firstMissing tb fuel (c.move m) = some k := by
        simpa [firstMissing, ht] using h
      unfold Machine.HaltsAfter
      rw [multi_succ_front, step_move M c m (hm _ _ ht), Option.bind_some]
      exact ih _ htail

def holes (tb : Program n) : Finset (Key n) :=
  Finset.univ.filter fun k => tb.get k = none

theorem missing_is_hole {tb : Program n} {c : Position n} {k : Key n} {fuel : ℕ}
    (h : firstMissing tb fuel c = some k) : k ∈ holes tb := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases he : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, he] at h
      subst k
      simp [holes, he]
    | some m =>
      exact ih (by simpa [firstMissing, he] using h)

theorem holes_add (tb : Program n) (k : Key n) (m : Move n) :
    holes ((k, m) :: tb) = (holes tb).erase k := by
  ext k'
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [Program.get]
  by_cases e : k' = k <;> simp [e]


def moves (n : ℕ) : List (Move n) := (List.finRange n).flatMap fun q =>
  (List.finRange 2).flatMap fun a => [⟨q, a, false⟩, ⟨q, a, true⟩]

theorem mem_moves (m : Move n) : m ∈ moves n := by
  obtain ⟨q, a, d⟩ := m
  rw [moves, List.mem_flatMap]
  refine ⟨q, by simp, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨a, by simp, ?_⟩
  cases d <;> simp

def checkTree [NeZero n] (limit : ℕ) : ℕ → Program n → List ℕ → Option (List ℕ)
  | 0, _, certs => some certs
  | fuel + 1, tb, certs =>
    match firstMissing tb limit (start n) with
    | none => match certs with
      | [] => none
      | v :: rest => if checkCertificate tb v then some rest else none
    | some k => (moves n).foldlM (fun rest m => checkTree limit fuel ((k, m) :: tb) rest) certs

theorem succeeds_each {α β : Type*} {items : List α} {f : β → α → Option β}
    {a b : β} (h : items.foldlM f a = some b) {i : α} (hi : i ∈ items) :
    ∃ x y, f x i = some y := by
  induction items generalizing a with
  | nil => simp at hi
  | cons head tail ih =>
    rw [List.foldlM_cons] at h
    cases hh : f a head with
    | none => simp [hh] at h
    | some mid =>
      simp only [hh] at h
      rcases List.mem_cons.mp hi with rfl | ht
      · exact ⟨_, _, hh⟩
      · exact ih h ht


end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

section Symmetry

variable {n : ℕ} [NeZero n]

def orient (mirror : Bool) (d : Dir) : Dir :=
  if mirror then match d with
  | .left => .right
  | .right => .left
  else d

def orientTape (mirror : Bool) (t : Tape Symbol) : Tape Symbol :=
  if mirror then ⟨t.head, t.right, t.left⟩ else t

def orientCfg (e : Fin n ≃ Fin n) (mirror : Bool) (c : Cfg Symbol (Fin n)) : Cfg Symbol (Fin n) :=
  ⟨c.q.map e, orientTape mirror c.tape⟩

def reindex (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool) : MachineOf n :=
  fun q a => (M (e.symm q) a).map fun (s, b) => (s.map e, ⟨b.symbol, orient mirror b.dir⟩)

theorem reindex_step (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) : (reindex M e mirror).step (orientCfg e mirror c) =
      (M.step c).map (orientCfg e mirror) := by
  obtain ⟨q, ⟨a, l, r⟩⟩ := c
  cases q with
  | none => rfl
  | some p =>
    cases mirror <;>
      simp only [Machine.step, orientCfg, orientTape, Bool.false_eq_true, if_false, if_true,
        Option.map_some, reindex, Equiv.symm_apply_apply]
    all_goals
      cases h : M p a with
      | none => rfl
      | some entry =>
        rcases entry with ⟨p', b, d⟩
        cases d <;> rfl

theorem reindex_init (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (mirror : Bool) :
    orientCfg e mirror (Machine.init []) = Machine.init [] := by
  cases mirror <;> simpa [orientCfg, orientTape, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk']
    using h0

theorem reindex_multi (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) (k : ℕ) :
    (reindex M e mirror).multiStep (orientCfg e mirror c) k =
      (M.multiStep c k).map (orientCfg e mirror) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases he : M.multiStep c k with
    | none => rfl
    | some c' => exact reindex_step M e mirror c'

theorem reindex_haltsAfter (M : MachineOf n) (e : Fin n ≃ Fin n) (h0 : e 0 = 0)
    (mirror : Bool) (k : ℕ) : (reindex M e mirror).HaltsAfter (Machine.init []) k ↔
      M.HaltsAfter (Machine.init []) k := by
  unfold Machine.HaltsAfter
  conv_lhs => rw [← reindex_init e h0 mirror, reindex_multi]
  exact Option.map_eq_none_iff


omit [NeZero n] in
theorem orient_command (m : Move n) (e : Fin n ≃ Fin n) :
    m.command.map (fun (q, b) => (q.map e, ⟨b.symbol, orient m.left b.dir⟩)) =
      (Move.mk (e m.state) m.write false).command := by
  rcases m with ⟨q, b, d⟩
  cases d <;> rfl

theorem first_reindex {M : MachineOf n} (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (m : Move n)
    (h : ongoing M (0, 0) = some m) :
    ongoing (reindex M e m.left) (0, 0) = some ⟨e m.state, m.write, false⟩ := by
  have he : e.symm 0 = (0 : Fin n) := e.symm_apply_eq.mpr h0.symm
  have hcmd := ongoing_command M (0, 0) m h
  change M 0 0 = m.command at hcmd
  have hr : reindex M e m.left 0 0 = (Move.mk (e m.state) m.write false).command := by
    unfold reindex
    rw [he, hcmd, orient_command]
  simp [ongoing, hr, Move.command]

end Symmetry

end BeaverBound

namespace C14H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver C14Completeness C14Stage2
open scoped Classical

/- ## Part 1: Finite Conjunction Helper and `vnOmegaV` Ordinal Theory -/

def bigAnd {ξ : Type*} {m : ℕ} : List (Semiformula ℒₛₑₜ ξ m) → Semiformula ℒₛₑₜ ξ m
  | [] => ⊤
  | φ :: φs => φ ⋏ bigAnd φs

lemma evalM_bigAnd {V : Type} {mem : V → V → Prop} {ξ : Type*} {m : ℕ}
    (e : Fin m → V) (ε : ξ → V) (l : List (Semiformula ℒₛₑₜ ξ m)) :
    evalM mem e ε (bigAnd l) ↔ ∀ φ ∈ l, evalM mem e ε φ := by
  induction l with
  | nil => simp [bigAnd, evalM_top]
  | cons φ φs ih =>
    simp only [bigAnd, evalM_and, ih, List.mem_cons, forall_eq_or_imp]

section ModelBridge

variable (M0 : ZFCModel)

lemma vnOmegaV_inductive :
    M0.mem (emptyV M0) (vnOmegaV M0) ∧
      ∀ y : M0.V, M0.mem y (vnOmegaV M0) → M0.mem (insertV M0 y y) (vnOmegaV M0) := by
  constructor
  · rw [mem_vnOmegaV_iff]; exact fun _ hI => hI.1
  · intro y hy
    rw [mem_vnOmegaV_iff] at hy ⊢
    exact fun I hI => hI.2 y (hy I hI)

lemma vnOmegaV_ind (φ : SetTheorySemiproposition 1) (ε : ℕ → M0.V)
    (h0 : evalM M0.mem ![emptyV M0] ε φ)
    (hs : ∀ y : M0.V, M0.mem y (vnOmegaV M0) → evalM M0.mem ![y] ε φ →
      evalM M0.mem ![insertV M0 y y] ε φ) :
    ∀ x : M0.V, M0.mem x (vnOmegaV M0) → evalM M0.mem ![x] ε φ := by
  obtain ⟨I, hI⟩ := sepV M0 (vnOmegaV M0) φ ε
  have hI_ind : M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I := by
    refine ⟨(hI _).mpr ⟨(vnOmegaV_inductive M0).1, h0⟩, fun y hy => ?_⟩
    obtain ⟨hyω, hyφ⟩ := (hI y).mp hy
    exact (hI _).mpr ⟨(vnOmegaV_inductive M0).2 y hyω, hs y hyω hyφ⟩
  intro x hx
  exact ((hI x).mp ((mem_vnOmegaV_iff M0).mp hx I hI_ind)).2

lemma vnOmegaV_zero_or_succ {r : M0.V} (hr : M0.mem r (vnOmegaV M0)) :
    r = emptyV M0 ∨ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ r = insertV M0 m m := by
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0] ▹ Rewriting.emb SetTheory.isEmpty) ⋎
      Semiformula.bexsMem (&0) (Rew.subst ![#1, #0] ▹ Rewriting.emb SetTheory.succ.dfn)
  have hφ : ∀ x : M0.V, evalM M0.mem ![x] (fun _ => vnOmegaV M0) φ ↔
      x = emptyV M0 ∨ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ x = insertV M0 m m := by
    intro x
    dsimp only [φ]
    rw [evalM_or, evalM_bexsMem]
    refine or_congr ?_ (exists_congr fun m => and_congr Iff.rfl ?_)
    · change evalM M0.mem ![x] _ ((Rewriting.emb SetTheory.isEmpty) ⇜ ![#0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.isEmpty ?_ rfl).trans (ev_isEmpty M0 x)
      funext i; fin_cases i; rfl
    · change evalM M0.mem (m :> x :> ![]) _ ((Rewriting.emb SetTheory.succ.dfn) ⇜ ![#1, #0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.succ.dfn ?_ rfl).trans (ev_succ M0 x m)
      funext i; fin_cases i <;> rfl
  exact (hφ r).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr (Or.inl rfl))
    (fun y hy _ => (hφ _).mpr (Or.inr ⟨y, hy, rfl⟩))
    r hr)

lemma vnOmegaV_trans_mem {x y : M0.V} (hx : M0.mem x (vnOmegaV M0)) (hyx : M0.mem y x) :
    M0.mem y (vnOmegaV M0) ∧ ∀ z : M0.V, M0.mem z y → M0.mem z x := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (#0)
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        Semiformula.ballMem (#0) (Semiformula.rel Language.Set.Rel.mem ![#0, #2]))
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => vnOmegaV M0) φ ↔
      ∀ y : M0.V, M0.mem y u → M0.mem y (vnOmegaV M0) ∧ ∀ z : M0.V, M0.mem z y → M0.mem z u := by
    intro u
    dsimp only [φ]
    rw [evalM_ballMem]
    refine forall₂_congr fun y _ => ?_
    rw [evalM_and, evalM_ballMem]
    rfl
  have hall := (hφ x).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr fun y hy => (not_mem_emptyV M0 y hy).elim)
    (fun u hu ih => (hφ _).mpr fun y hy => by
      rcases (mem_insertV M0).mp hy with rfl | hyu
      · exact ⟨hu, fun z hz => (mem_insertV M0).mpr (Or.inr hz)⟩
      · obtain ⟨hyω, htrans⟩ := ((hφ u).mp ih) y hyu
        exact ⟨hyω, fun z hz => (mem_insertV M0).mpr (Or.inr (htrans z hz))⟩)
    x hx)
  exact hall y hyx

lemma vnOmegaV_zero_le {y : M0.V} (hy : M0.mem y (vnOmegaV M0)) :
    y = emptyV M0 ∨ M0.mem (emptyV M0) y := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.eq ![#0, &0] ⋎
      Semiformula.rel Language.Set.Rel.mem ![&0, #0]
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => emptyV M0) φ ↔
      u = emptyV M0 ∨ M0.mem (emptyV M0) u := by
    intro u; dsimp only [φ]; rw [evalM_or]; rfl
  exact (hφ y).mp (vnOmegaV_ind M0 φ (fun _ => emptyV M0)
    ((hφ _).mpr (Or.inl rfl))
    (fun u _ ih => (hφ _).mpr (Or.inr ((mem_insertV M0).mpr
      (by rcases (hφ u).mp ih with rfl | h0; exact Or.inl rfl; exact Or.inr h0))))
    y hy)

lemma vnOmegaV_succ_le_of_mem {x y : M0.V}
    (_hx : M0.mem x (vnOmegaV M0)) (hy : M0.mem y (vnOmegaV M0)) (hxy : M0.mem x y) :
    M0.mem (insertV M0 x x) y ∨ insertV M0 x x = y := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.mem ![&0, #0] 🡒
      (Semiformula.rel Language.Set.Rel.mem ![&1, #0] ⋎
        Semiformula.rel Language.Set.Rel.eq ![&1, #0])
  let ε : ℕ → M0.V := fun k => if k = 0 then x else insertV M0 x x
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] ε φ ↔
      (M0.mem x u → M0.mem (insertV M0 x x) u ∨ insertV M0 x x = u) := by
    intro u; dsimp only [φ]; rw [evalM_imp, evalM_or]; rfl
  exact ((hφ y).mp (vnOmegaV_ind M0 φ ε
    ((hφ _).mpr fun h => (not_mem_emptyV M0 x h).elim)
    (fun u _ ih => (hφ _).mpr fun hxu => by
      rcases (mem_insertV M0).mp hxu with rfl | hxu'
      · exact Or.inr rfl
      · left
        rcases ((hφ u).mp ih) hxu' with h1 | h2
        · exact (mem_insertV M0).mpr (Or.inr h1)
        · exact (mem_insertV M0).mpr (Or.inl h2))
    y hy)) hxy

lemma vnOmegaV_trichotomy {x y : M0.V}
    (hx : M0.mem x (vnOmegaV M0)) (hy : M0.mem y (vnOmegaV M0)) :
    M0.mem x y ∨ x = y ∨ M0.mem y x := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (&0)
      (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
        Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
        Semiformula.rel Language.Set.Rel.mem ![#0, #1])
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => vnOmegaV M0) φ ↔
      ∀ v : M0.V, M0.mem v (vnOmegaV M0) → M0.mem u v ∨ u = v ∨ M0.mem v u := by
    intro u; dsimp only [φ]; rw [evalM_ballMem]
    refine forall₂_congr fun v _ => ?_
    rw [evalM_or, evalM_or]; rfl
  exact ((hφ x).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr fun v hv => by
      rcases vnOmegaV_zero_le M0 hv with rfl | h0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h0)
    (fun u hu ih => (hφ _).mpr fun v hv => by
      rcases ((hφ u).mp ih) v hv with huv | rfl | hvu
      · rcases vnOmegaV_succ_le_of_mem M0 hu hv huv with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((mem_insertV M0).mpr (Or.inl rfl)))
      · exact Or.inr (Or.inr ((mem_insertV M0).mpr (Or.inr hvu))))
    x hx)) y hy

/- ## Part 2: Total `intSuccV`, `intPredV`, `intLtV`, `intNegV` on `intSetV M0` -/

lemma exists_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ u' : M0.V, M0.mem u' (intSetV M0) ∧
      ∀ w : M0.V, mEv M0 ![w, u] Constant14.integerSucc.dfn ↔ w = u' := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · refine ⟨kpairV M0 (vnNatV M0 0) (insertV M0 r r),
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩,
      fun w => ?_⟩
    rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
    simp [h01]
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 0, encodeIntV_mem M0 0, fun w => ?_⟩
      rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          emptyV M0 = insertV M0 m m ∧ w = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        exact not_mem_emptyV M0 m (hm ▸ (mem_insertV M0).mpr (Or.inl rfl))
      have h0eq : (emptyV M0 = vnNatV M0 0) ↔ True := iff_true_intro rfl
      simp only [eq_false h01.symm, h0eq, false_and, false_or, true_and, hno, or_false]
    · refine ⟨kpairV M0 (vnNatV M0 1) m,
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩, fun w => ?_⟩
      rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
      have hne0 : insertV M0 m m ≠ vnNatV M0 0 := by
        intro h
        change insertV M0 m m = emptyV M0 at h
        exact not_mem_emptyV M0 m (h ▸ (mem_insertV M0).mpr (Or.inl rfl))
      simp only [h01.symm, false_and, false_or, true_and, hne0]
      constructor
      · rintro ⟨m', _, hsucc, rfl⟩
        have hmm : m = m' := succV_inj M0 hsucc
        subst hmm; rfl
      · rintro rfl
        exact ⟨m, hm, rfl, rfl⟩

noncomputable def intSuccV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intSuccV M0 hu).choose else emptyV M0

lemma intSuccV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intSuccV M0 u) (intSetV M0) := by
  unfold intSuccV; rw [dif_pos hu]; exact (exists_intSuccV M0 hu).choose_spec.1

lemma ev_integerSucc_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] Constant14.integerSucc.dfn ↔ w = intSuccV M0 u := by
  unfold intSuccV; rw [dif_pos hu]; exact (exists_intSuccV M0 hu).choose_spec.2 w

lemma exists_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ u' : M0.V, M0.mem u' (intSetV M0) ∧ intSuccV M0 u' = u := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 (-1), encodeIntV_mem M0 (-1), ?_⟩
      symm
      rw [← ev_integerSucc_iff M0 (encodeIntV_mem M0 (-1)), ev_integerSucc_encode]
      rfl
    · let u' := kpairV M0 (vnNatV M0 0) m
      have hu' : M0.mem u' (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), hm⟩
      refine ⟨u', hu', ?_⟩
      symm
      rw [← ev_integerSucc_iff M0 hu', ev_integerSucc_of_mem M0 hu']
      left
      simp [u', pi1V_kpairV, pi2V_kpairV]
  · let u' := kpairV M0 (vnNatV M0 1) (insertV M0 r r)
    have hu' : M0.mem u' (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), (vnOmegaV_inductive M0).2 r hr⟩
    refine ⟨u', hu', ?_⟩
    symm
    rw [← ev_integerSucc_iff M0 hu', ev_integerSucc_of_mem M0 hu']
    right
    refine ⟨by simp [u', pi1V_kpairV], Or.inr ⟨r, hr, by simp [u', pi2V_kpairV], rfl⟩⟩

lemma intSuccV_inj {u₁ u₂ : M0.V} (h₁ : M0.mem u₁ (intSetV M0)) (h₂ : M0.mem u₂ (intSetV M0))
    (heq : intSuccV M0 u₁ = intSuccV M0 u₂) : u₁ = u₂ := by
  have hs1 : mEv M0 ![intSuccV M0 u₂, u₁] Constant14.integerSucc.dfn :=
    (ev_integerSucc_iff M0 h₁ _).mpr heq.symm
  have hs2 : mEv M0 ![intSuccV M0 u₂, u₂] Constant14.integerSucc.dfn :=
    (ev_integerSucc_iff M0 h₂ _).mpr rfl
  rw [ev_integerSucc_of_mem M0 h₁] at hs1
  rw [ev_integerSucc_of_mem M0 h₂] at hs2
  obtain ⟨a₁, ha₁, r₁, hr₁, rfl⟩ := (mem_prodV M0).mp h₁
  obtain ⟨a₂, ha₂, r₂, hr₂, rfl⟩ := (mem_prodV M0).mp h₂
  rw [pi1V_kpairV, pi2V_kpairV] at hs1 hs2
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases hs1 with ⟨rfl, hw1⟩ | ⟨rfl, ⟨rfl, hw1⟩ | ⟨m₁, _, hr1, hw1⟩⟩ <;>
    rcases hs2 with ⟨rfl, hw2⟩ | ⟨rfl, ⟨rfl, hw2⟩ | ⟨m₂, _, hr2, hw2⟩⟩
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    rw [succV_inj M0 hsucc]
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    change insertV M0 r₁ r₁ = emptyV M0 at hsucc
    exact (not_mem_emptyV M0 r₁ (hsucc ▸ (mem_insertV M0).mpr (Or.inl rfl))).elim
  · exact (h01 (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    change emptyV M0 = insertV M0 r₂ r₂ at hsucc
    exact (not_mem_emptyV M0 r₂ (hsucc.symm ▸ (mem_insertV M0).mpr (Or.inl rfl))).elim
  · rfl
  · exact (h01 (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · exact (h01.symm (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · exact (h01.symm (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · have hm : m₁ = m₂ := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    subst hm; rw [hr1, hr2]

noncomputable def intPredV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intPredV M0 hu).choose else emptyV M0

lemma intPredV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intPredV M0 u) (intSetV M0) := by
  unfold intPredV; rw [dif_pos hu]; exact (exists_intPredV M0 hu).choose_spec.1

lemma intSuccV_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intSuccV M0 (intPredV M0 u) = u := by
  unfold intPredV; rw [dif_pos hu]; exact (exists_intPredV M0 hu).choose_spec.2

lemma intPredV_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intPredV M0 (intSuccV M0 u) = u :=
  intSuccV_inj M0 (intPredV_mem M0 (intSuccV_mem M0 hu)) hu (intSuccV_intPredV M0 (intSuccV_mem M0 hu))

lemma ev_integerPred_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] Constant14.integerPred.dfn ↔ w = intPredV M0 u := by
  unfold Constant14.integerPred.dfn
  rw [mEv_or, mEv_and, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w u _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_mem M0 (et_bvar1 M0 w _) (et_const0 M0 (dc_integers M0) _),
      ev_nest2 M0 Constant14.integerSucc.dfn (et_bvar2 M0 w u _) (et_bvar1 M0 w _),
      ev_faf_notMem M0 (et_bvar2 M0 w u _) (et_const0 M0 (dc_integers M0) _)]
  simp only [hu, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw, hsucc⟩
    rw [ev_integerSucc_iff M0 hw] at hsucc
    exact intSuccV_inj M0 hw (intPredV_mem M0 hu) (hsucc.symm.trans (intSuccV_intPredV M0 hu).symm)
  · rintro rfl
    refine ⟨intPredV_mem M0 hu, ?_⟩
    rw [ev_integerSucc_iff M0 (intPredV_mem M0 hu), intSuccV_intPredV M0 hu]

/- ## Part 3: Order `intLtV`, Negation `intNegV`, Total `nextStepV`, and `not_halts_of_invariant` -/

def intLtV (u v : M0.V) : Prop :=
  (pi1V M0 u = vnNatV M0 1 ∧ pi1V M0 v = vnNatV M0 0) ∨
  (pi1V M0 u = vnNatV M0 0 ∧ pi1V M0 v = vnNatV M0 0 ∧ M0.mem (pi2V M0 u) (pi2V M0 v)) ∨
  (pi1V M0 u = vnNatV M0 1 ∧ pi1V M0 v = vnNatV M0 1 ∧ M0.mem (pi2V M0 v) (pi2V M0 u))

def intLeV (u v : M0.V) : Prop := u = v ∨ intLtV M0 u v

def intLtFormula : SetTheorySemisentence 2 :=
  f“u v. (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 0)) ∨
         (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 0) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 0) ∧
          !SetTheory.kpair.π₂.dfn u ∈ !SetTheory.kpair.π₂.dfn v) ∨
         (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₂.dfn v ∈ !SetTheory.kpair.π₂.dfn u)”

lemma ev_intLt (u v : M0.V) : mEv M0 ![u, v] intLtFormula ↔ intLtV M0 u v := by
  unfold intLtFormula intLtV
  rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and, mEv_and, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 1) _))
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 0) _)))
    (or_congr
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 0) _))
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 0) _))
          (ev_faf_mem M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 u _))
            (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ u v _)))))
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 1) _))
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 1) _))
          (ev_faf_mem M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 u v _))
            (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 _ u _))))))

lemma intLtV_irrefl (u : M0.V) : ¬ intLtV M0 u u := by
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rintro (⟨h1, h0⟩ | ⟨_, _, hm⟩ | ⟨_, _, hm⟩)
  · exact h01 (h0.symm.trans h1)
  · exact irreflV M0 _ hm
  · exact irreflV M0 _ hm

lemma intLtV_asymm {u v : M0.V} (huv : intLtV M0 u v) (hvu : intLtV M0 v u) : False := by
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ <;>
    rcases hvu with ⟨g1, g2⟩ | ⟨g1, g2, gm⟩ | ⟨g1, g2, gm⟩
  · exact h01 (h2.symm.trans g1)
  · exact h01 (g2.symm.trans h1)
  · exact h01 (h2.symm.trans g1)
  · exact h01 (h2.symm.trans g1)
  · exact asymmV M0 hm gm
  · exact h01 (h1.symm.trans g2)
  · exact h01 (g2.symm.trans h1)
  · exact h01 (g1.symm.trans h2)
  · exact asymmV M0 hm gm

lemma intLtV_trans {u v w : M0.V} (hu : M0.mem u (intSetV M0))
    (hv : M0.mem v (intSetV M0)) (hw : M0.mem w (intSetV M0))
    (huv : intLtV M0 u v) (hvw : intLtV M0 v w) : intLtV M0 u w := by
  obtain ⟨_, _, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨_, _, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
  obtain ⟨_, _, rw_, hrw, rfl⟩ := (mem_prodV M0).mp hw
  simp only [intLtV, pi1V_kpairV, pi2V_kpairV] at huv hvw ⊢
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ <;>
    rcases hvw with ⟨g1, g2⟩ | ⟨g1, g2, gm⟩ | ⟨g1, g2, gm⟩
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inl ⟨h1, g2⟩
  · exact (h01 (h2.symm.trans g1)).elim
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inr (Or.inl ⟨h1, g2, (vnOmegaV_trans_mem M0 hrw gm).2 _ hm⟩)
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inl ⟨h1, g2⟩
  · exact (h01 (g1.symm.trans h2)).elim
  · exact Or.inr (Or.inr ⟨h1, g2, (vnOmegaV_trans_mem M0 hru hm).2 _ gm⟩)

lemma intLtV_trichotomy {u v : M0.V} (hu : M0.mem u (intSetV M0)) (hv : M0.mem v (intSetV M0)) :
    intLtV M0 u v ∨ u = v ∨ intLtV M0 v u := by
  obtain ⟨au, hau, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨av, hav, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
  obtain ⟨su, hsu, rfl⟩ := (mem_vnNatV_iff M0).mp hau
  obtain ⟨sv, hsv, rfl⟩ := (mem_vnNatV_iff M0).mp hav
  simp only [intLtV, pi1V_kpairV, pi2V_kpairV]
  interval_cases su <;> interval_cases sv
  · rcases vnOmegaV_trichotomy M0 hru hrv with h | rfl | h
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · rcases vnOmegaV_trichotomy M0 hru hrv with h | rfl | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, h⟩))

lemma intLtV_self_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intLtV M0 u (intSuccV M0 u) := by
  have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
  rw [ev_integerSucc_of_mem M0 hu] at hs
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  rw [pi1V_kpairV, pi2V_kpairV] at hs
  rcases hs with ⟨rfl, heq⟩ | ⟨rfl, ⟨rfl, heq⟩ | ⟨m, _, rfl, heq⟩⟩
  · rw [heq]; right; left
    simp only [pi1V_kpairV, pi2V_kpairV, true_and]
    exact (mem_insertV M0).mpr (Or.inl rfl)
  · rw [heq]; left
    simp only [encodeIntV, pi1V_kpairV, and_self]
  · rw [heq]; right; right
    simp only [pi1V_kpairV, pi2V_kpairV, true_and]
    exact (mem_insertV M0).mpr (Or.inl rfl)

lemma intLtV_iff_intLeV_intSuccV {u v : M0.V}
    (hu : M0.mem u (intSetV M0)) (hv : M0.mem v (intSetV M0)) :
    intLtV M0 u v ↔ intLeV M0 (intSuccV M0 u) v := by
  constructor
  · intro huv
    have hsu := intSuccV_mem M0 hu
    rcases intLtV_trichotomy M0 hsu hv with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq
    · exfalso
      have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
      rw [ev_integerSucc_of_mem M0 hu] at hs
      obtain ⟨au, hau, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
      obtain ⟨av, hav, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
      rw [pi1V_kpairV, pi2V_kpairV] at hs
      have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
      rcases hs with ⟨rfl, heq⟩ | ⟨rfl, ⟨rfl, heq⟩ | ⟨m, hm, rfl, heq⟩⟩
      · rw [heq] at hgt
        simp only [intLtV, pi1V_kpairV, pi2V_kpairV, eq_false h01, false_and, and_false,
          or_false, false_or, true_and] at huv hgt
        obtain ⟨hav0, h1⟩ := huv
        rw [hav0] at hgt
        simp only [eq_false h01, false_and, false_or, true_and] at hgt
        rcases (mem_insertV M0).mp hgt with rfl | h3
        · exact irreflV M0 _ h1
        · exact asymmV M0 h1 h3
      · rw [heq] at hgt
        simp only [intLtV, encodeIntV, pi1V_kpairV, pi2V_kpairV, eq_false h01, eq_false h01.symm,
          false_and, and_false, or_false, false_or, true_and] at huv hgt
        rcases huv with hav0 | ⟨hav1, h1⟩
        · rw [hav0] at hgt
          simp only [eq_false h01, false_and, false_or, true_and] at hgt
          exact not_mem_emptyV M0 _ hgt
        · exact not_mem_emptyV M0 _ h1
      · rw [heq] at hgt
        simp only [intLtV, pi1V_kpairV, pi2V_kpairV, eq_false h01.symm, false_and,
          and_false, false_or, true_and] at huv hgt
        rcases huv with hav0 | ⟨hav1, h1⟩
        · rw [hav0] at hgt
          simp only [eq_false h01, false_and] at hgt
        · rw [hav1] at hgt
          simp only [true_and] at hgt
          rcases (mem_insertV M0).mp h1 with rfl | h3
          · exact irreflV M0 _ hgt
          · exact asymmV M0 hgt h3
  · rintro (rfl | hlt)
    · exact intLtV_self_intSuccV M0 hu
    · exact intLtV_trans M0 hu (intSuccV_mem M0 hu) hv (intLtV_self_intSuccV M0 hu) hlt

lemma intLtV_intPredV_self {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intLtV M0 (intPredV M0 u) u := by
  have h := intLtV_self_intSuccV M0 (intPredV_mem M0 hu)
  rwa [intSuccV_intPredV M0 hu] at h

/- Generic `constFunV` and `updateFunV` on arbitrary `(X, Y)` -/

lemma exists_constFunV (X Y c : M0.V) (hc : M0.mem c Y) :
    ∃ g : M0.V, ∀ p : M0.V, M0.mem p g ↔ ∃ u : M0.V, M0.mem u X ∧ p = kpairV M0 u c := by
  let ambient := prodV M0 X Y
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Rew.subst ![#1, #0, &0] ▹ Rewriting.emb SetTheory.kpair.dfn)
  obtain ⟨g, hg⟩ := sepV M0 ambient φ (fun _ => c)
  refine ⟨g, fun p => ?_⟩
  rw [hg p]
  have hφ : evalM M0.mem ![p] (fun _ => c) φ ↔ ∃ u : M0.V, p = kpairV M0 u c := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun u => ?_
    change evalM M0.mem (u :> p :> ![]) _ ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, #0, &0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u c)
    funext i; fin_cases i <;> rfl
  rw [hφ]
  constructor
  · rintro ⟨hp, u, rfl⟩
    exact ⟨u, ((kpairV_mem_prodV M0).mp hp).1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(kpairV_mem_prodV M0).mpr ⟨hu, hc⟩, u, rfl⟩

noncomputable def constFunV (X Y c : M0.V) (hc : M0.mem c Y) : M0.V :=
  (exists_constFunV M0 X Y c hc).choose

lemma mem_constFunV {X Y c p : M0.V} (hc : M0.mem c Y) :
    M0.mem p (constFunV M0 X Y c hc) ↔ ∃ u : M0.V, M0.mem u X ∧ p = kpairV M0 u c :=
  (exists_constFunV M0 X Y c hc).choose_spec p

lemma constFunV_mem_funs {X Y c : M0.V} (hc : M0.mem c Y) :
    M0.mem (constFunV M0 X Y c hc) (funsV M0 X Y) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := (mem_constFunV M0 hc).mp hp
    exact (kpairV_mem_prodV M0).mpr ⟨hu, hc⟩
  · intro u hu
    refine ⟨c, (mem_constFunV M0 hc).mpr ⟨u, hu, rfl⟩, fun y hy => ?_⟩
    obtain ⟨_, _, heq⟩ := (mem_constFunV M0 hc).mp hy
    exact (kpairV_inj M0 heq).2

lemma constFunV_app {X Y c u : M0.V} (hc : M0.mem c Y) (hu : M0.mem u X) :
    zfcAppV M0 (constFunV M0 X Y c hc) u = c :=
  zfcAppV_of_mem_funs M0 (constFunV_mem_funs M0 hc) hu ((mem_constFunV M0 hc).mpr ⟨u, hu, rfl⟩)

lemma exists_updateFunV (X Y g pos val : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 X Y) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) := by
  let ambient := prodV M0 X Y
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0, &1, &2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        (∀¹ (∼(Rew.subst ![#1, &1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))))
  let ε : ℕ → M0.V := fun k => if k = 0 then g else if k = 1 then pos else val
  obtain ⟨g', hg'⟩ := sepV M0 ambient φ ε
  refine ⟨g', fun p => ?_⟩
  rw [hg' p]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_or, evalM_and, evalM_all]
  refine or_congr ?_ (and_congr Iff.rfl (forall_congr' fun v => ?_))
  · change evalM M0.mem ![p] ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, &2]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos val)
    funext i; fin_cases i <;> rfl
  · rw [evalM_not]
    refine not_congr ?_
    change evalM M0.mem (v :> p :> ![]) ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, &1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos v)
    funext i; fin_cases i <;> rfl

noncomputable def updateFunV (X Y g pos val : M0.V) : M0.V :=
  (exists_updateFunV M0 X Y g pos val).choose

lemma mem_updateFunV {X Y p g pos val : M0.V} :
    M0.mem p (updateFunV M0 X Y g pos val) ↔
      M0.mem p (prodV M0 X Y) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) :=
  (exists_updateFunV M0 X Y g pos val).choose_spec p

lemma updateFunV_mem_funs {X Y g pos val : M0.V}
    (hg : M0.mem g (funsV M0 X Y)) (hpos : M0.mem pos X) (hval : M0.mem val Y) :
    M0.mem (updateFunV M0 X Y g pos val) (funsV M0 X Y) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_updateFunV M0).mp hp).1, fun u hu => ?_⟩
  by_cases hup : u = pos
  · subst hup
    refine ⟨val, (mem_updateFunV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩, ?_⟩
    intro y hy
    rcases ((mem_updateFunV M0).mp hy).2 with heq | ⟨_, hne⟩
    · exact (kpairV_inj M0 heq).2
    · exact (hne y rfl).elim
  · obtain ⟨y0, hy0, hyeq⟩ := huniq u hu
    refine ⟨y0, ?_, ?_⟩
    · exact (mem_updateFunV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩
    · intro y hy
      rcases ((mem_updateFunV M0).mp hy).2 with heq | ⟨hyg, _⟩
      · exact (hup (kpairV_inj M0 heq).1).elim
      · exact hyeq y hyg

lemma updateFunV_app {X Y g pos val u : M0.V}
    (hg : M0.mem g (funsV M0 X Y)) (hpos : M0.mem pos X) (hval : M0.mem val Y)
    (hu : M0.mem u X) :
    zfcAppV M0 (updateFunV M0 X Y g pos val) u = if u = pos then val else zfcAppV M0 g u := by
  have hf := updateFunV_mem_funs M0 hg hpos hval
  by_cases hup : u = pos
  · subst hup
    rw [if_pos rfl]
    exact zfcAppV_of_mem_funs M0 hf hpos
      ((mem_updateFunV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩)
  · rw [if_neg hup]
    obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
    obtain ⟨y0, hy0, _⟩ := huniq u hu
    have happ_g : zfcAppV M0 g u = y0 := zfcAppV_of_mem_funs M0 hg hu hy0
    rw [happ_g]
    exact zfcAppV_of_mem_funs M0 hf hu
      ((mem_updateFunV M0).mpr ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩)

/- ## Part 4: `intNegV`, `flipTapeV`, Total `nextStepV`, and `HasNonHaltingInvariant` -/

def intNegFormula : SetTheorySemisentence 2 :=
  f“y u.
    (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 0) ∧
      !SetTheory.kpair.π₂.dfn u = !(Constant14.numeral 0) ∧
      y = !Constant14.integerZero) ∨
    (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 0) ∧
      ∃ m ∈ !SetTheory.isω,
        !SetTheory.kpair.π₂.dfn u = !SetTheory.succ.dfn m ∧
        y = !SetTheory.kpair.dfn (!(Constant14.numeral 1)) m) ∨
    (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
      y = !SetTheory.kpair.dfn (!(Constant14.numeral 0))
        (!SetTheory.succ.dfn (!SetTheory.kpair.π₂.dfn u)))”

lemma ev_intNegFormula (y u : M0.V) :
    mEv M0 ![y, u] intNegFormula ↔
      (pi1V M0 u = vnNatV M0 0 ∧ pi2V M0 u = vnNatV M0 0 ∧ y = encodeIntV M0 0) ∨
      (pi1V M0 u = vnNatV M0 0 ∧
        ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ pi2V M0 u = insertV M0 m m ∧
          y = kpairV M0 (vnNatV M0 1) m) ∨
      (pi1V M0 u = vnNatV M0 1 ∧
        y = kpairV M0 (vnNatV M0 0) (insertV M0 (pi2V M0 u) (pi2V M0 u))) := by
  unfold intNegFormula
  rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 0) _))
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 0) _))
        (ev_faf_eq M0 (et_bvar1 M0 y _) (et_const0 M0 (dc_integerZero M0) _))))
    (or_congr
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 0) _))
        ?_)
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 y u _)) (et_const0 M0 (dc_numeral M0 1) _))
        (ev_faf_eq M0 (et_bvar1 M0 y _)
          (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
            (et_comp1 M0 (ev_succ M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ y u _)))))))
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_isω M0) _)]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 m (vnOmegaV M0) y u _))
      (et_comp1 M0 (ev_succ M0) (et_bvar2 M0 _ m _)))
    (ev_faf_eq M0 (et_bvar3 M0 m (vnOmegaV M0) y _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 1) _) (et_bvar2 M0 _ m _)))

lemma exists_intNegV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ y : M0.V, M0.mem y (intSetV M0) ∧ ∀ w : M0.V, mEv M0 ![w, u] intNegFormula ↔ w = y := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 0, encodeIntV_mem M0 0, fun w => ?_⟩
      rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV]
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          emptyV M0 = insertV M0 m m ∧ w = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        exact not_mem_emptyV M0 m (hm ▸ (mem_insertV M0).mpr (Or.inl rfl))
      have h0eq : (emptyV M0 = vnNatV M0 0) ↔ True := iff_true_intro rfl
      simp only [eq_false h01, h0eq, false_and, true_and, hno, or_false]
    · refine ⟨kpairV M0 (vnNatV M0 1) m,
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩, fun w => ?_⟩
      rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV]
      have hne0 : insertV M0 m m ≠ vnNatV M0 0 := fun h => by
        change insertV M0 m m = emptyV M0 at h
        exact not_mem_emptyV M0 m (h ▸ (mem_insertV M0).mpr (Or.inl rfl))
      simp only [h01, hne0, false_and, false_or, or_false, true_and]
      constructor
      · rintro ⟨m', _, hsucc, rfl⟩
        have hmm : m = m' := succV_inj M0 hsucc
        subst hmm; rfl
      · rintro rfl
        exact ⟨m, hm, rfl, rfl⟩
  · refine ⟨kpairV M0 (vnNatV M0 0) (insertV M0 r r),
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩,
      fun w => ?_⟩
    rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV]
    simp [h01.symm]

noncomputable def intNegV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intNegV M0 hu).choose else emptyV M0

lemma intNegV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intNegV M0 u) (intSetV M0) := by
  unfold intNegV; rw [dif_pos hu]; exact (exists_intNegV M0 hu).choose_spec.1

lemma ev_intNeg_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] intNegFormula ↔ w = intNegV M0 u := by
  unfold intNegV; rw [dif_pos hu]; exact (exists_intNegV M0 hu).choose_spec.2 w

lemma intNegV_zero : intNegV M0 (encodeIntV M0 0) = encodeIntV M0 0 := by
  symm
  rw [← ev_intNeg_iff M0 (encodeIntV_mem M0 0), ev_intNegFormula]
  left; simp [encodeIntV, pi1V_kpairV, pi2V_kpairV]

lemma intNegV_invol {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intNegV M0 (intNegV M0 u) = u := by
  have h1 := (ev_intNeg_iff M0 hu (intNegV M0 u)).mpr rfl
  rw [ev_intNegFormula] at h1
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  rw [pi1V_kpairV, pi2V_kpairV] at h1
  rcases h1 with ⟨rfl, rfl, heq⟩ | ⟨rfl, m, hm, rfl, heq⟩ | ⟨rfl, heq⟩
  · rw [heq, intNegV_zero]; rfl
  · rw [heq]
    symm
    have hmem : M0.mem (kpairV M0 (vnNatV M0 1) m) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩
    rw [← ev_intNeg_iff M0 hmem, ev_intNegFormula]
    right; right; simp [pi1V_kpairV, pi2V_kpairV]
  · rw [heq]
    symm
    have hmem : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 r r)) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩
    rw [← ev_intNeg_iff M0 hmem, ev_intNegFormula]
    right; left
    exact ⟨pi1V_kpairV M0 _ _, r, hr, pi2V_kpairV M0 _ _, rfl⟩

lemma intNegV_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intNegV M0 (intSuccV M0 u) = intPredV M0 (intNegV M0 u) := by
  have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
  rw [ev_integerSucc_of_mem M0 hu] at hs
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  rw [pi1V_kpairV, pi2V_kpairV] at hs
  rcases hs with ⟨rfl, hsu⟩ | ⟨rfl, ⟨rfl, hsu⟩ | ⟨m, hm, rfl, hsu⟩⟩
  · have hneg_s : intNegV M0 (intSuccV M0 (kpairV M0 (vnNatV M0 0) r)) =
        kpairV M0 (vnNatV M0 1) r := by
      rw [hsu]; symm
      have hm' : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 r r)) (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩
      rw [← ev_intNeg_iff M0 hm', ev_intNegFormula]
      right; left; exact ⟨pi1V_kpairV M0 _ _, r, hr, pi2V_kpairV M0 _ _, rfl⟩
    rw [hneg_s]
    rw [← ev_integerPred_iff M0 (intNegV_mem M0 hu)]
    have hnu := (ev_intNeg_iff M0 hu (intNegV M0 (kpairV M0 (vnNatV M0 0) r))).mpr rfl
    rw [ev_intNegFormula, pi1V_kpairV, pi2V_kpairV] at hnu
    have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
    rcases hnu with ⟨_, rfl, hneq⟩ | ⟨_, m, hm, rfl, hneq⟩ | ⟨h1, _⟩
    · rw [hneq, ev_integerPred_encode]; rfl
    · rw [hneq, ev_integerPred_iff M0
        ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩)]
      symm
      apply intSuccV_inj M0
        (intPredV_mem M0 ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩))
        ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), (vnOmegaV_inductive M0).2 m hm⟩)
      rw [intSuccV_intPredV M0 ((kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩)]
      have hm2 : M0.mem (kpairV M0 (vnNatV M0 1) (insertV M0 m m)) (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), (vnOmegaV_inductive M0).2 m hm⟩
      rw [← ev_integerSucc_iff M0 hm2, ev_integerSucc_of_mem M0 hm2]
      right; exact ⟨pi1V_kpairV M0 _ _, Or.inr ⟨m, hm, pi2V_kpairV M0 _ _, rfl⟩⟩
    · exact (h01 h1).elim
  · rw [hsu, intNegV_zero]
    have hneg_u : intNegV M0 (kpairV M0 (vnNatV M0 1) (vnNatV M0 0)) = encodeIntV M0 1 := by
      symm; rw [← ev_intNeg_iff M0 hu, ev_intNegFormula]
      right; right; simp [encodeIntV, vnNatV, pi1V_kpairV, pi2V_kpairV]
    rw [hneg_u]
    rw [← ev_integerPred_iff M0 (encodeIntV_mem M0 1), ev_integerPred_encode]
    rfl
  · have hneg_s : intNegV M0 (intSuccV M0 (kpairV M0 (vnNatV M0 1) (insertV M0 m m))) =
        kpairV M0 (vnNatV M0 0) (insertV M0 m m) := by
      rw [hsu]; symm
      have hm1 : M0.mem (kpairV M0 (vnNatV M0 1) m) (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩
      rw [← ev_intNeg_iff M0 hm1, ev_intNegFormula]
      right; right; simp [pi1V_kpairV, pi2V_kpairV]
    have hneg_u : intNegV M0 (kpairV M0 (vnNatV M0 1) (insertV M0 m m)) =
        kpairV M0 (vnNatV M0 0) (insertV M0 (insertV M0 m m) (insertV M0 m m)) := by
      symm; rw [← ev_intNeg_iff M0 hu, ev_intNegFormula]
      right; right; simp [pi1V_kpairV, pi2V_kpairV]
    rw [hneg_s, hneg_u]
    have hm1 : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 m m)) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 m hm⟩
    have hm2 : M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 (insertV M0 m m) (insertV M0 m m))) (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2),
        (vnOmegaV_inductive M0).2 _ ((vnOmegaV_inductive M0).2 m hm)⟩
    apply intSuccV_inj M0 hm1 (intPredV_mem M0 hm2)
    rw [intSuccV_intPredV M0 hm2]
    symm
    rw [← ev_integerSucc_iff M0 hm1, ev_integerSucc_of_mem M0 hm1]
    left; simp [pi1V_kpairV, pi2V_kpairV]

lemma intNegV_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intNegV M0 (intPredV M0 u) = intSuccV M0 (intNegV M0 u) := by
  have h1 := intNegV_intSuccV M0 (intPredV_mem M0 hu)
  rw [intSuccV_intPredV M0 hu] at h1
  have h2 := congrArg (intSuccV M0) h1
  rw [intSuccV_intPredV M0 (intNegV_mem M0 (intPredV_mem M0 hu))] at h2
  exact h2.symm

lemma exists_flipTapeV (g : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      ∃ u : M0.V, M0.mem u (intSetV M0) ∧
        ∃ v : M0.V, M0.mem v (vnNatV M0 2) ∧
          p = kpairV M0 u v ∧ M0.mem (kpairV M0 (intNegV M0 u) v) g := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&1)
      (Semiformula.bexsMem (&2)
        ((Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          (∃¹ ((Rew.subst ![#0, #2] ▹ Rewriting.emb intNegFormula) ⋏
            (∃¹ ((Rew.subst ![#0, #1, #2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
              Semiformula.rel Language.Set.Rel.mem ![#0, &0]))))))
  let ε : ℕ → M0.V := fun k => if k = 0 then g else if k = 1 then intSetV M0 else vnNatV M0 2
  obtain ⟨g', hg'⟩ := sepV M0 ambient φ ε
  refine ⟨g', fun p => ?_⟩
  rw [hg' p]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_bexsMem]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [evalM_bexsMem]
  refine exists_congr fun v => and_congr Iff.rfl ?_
  rw [evalM_and]
  refine and_congr ?_ ?_
  · change evalM M0.mem (v :> u :> p :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u v)
    funext i; fin_cases i <;> rfl
  · rw [evalM_exs]
    constructor
    · rintro ⟨u', hu', q, hq, hqmem⟩
      change evalM M0.mem (u' :> v :> u :> p :> ![]) ε
        ((Rewriting.emb intNegFormula) ⇜ ![#0, #2]) at hu'
      rw [evalM_subst, evalM_emb] at hu'
      have hu'_eq : u' = intNegV M0 u := (ev_intNeg_iff M0 hu u').mp (by
        refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mp hu'
        funext i; fin_cases i <;> rfl)
      subst hu'_eq
      change evalM M0.mem (q :> intNegV M0 u :> v :> u :> p :> ![]) ε
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2]) at hq
      rw [evalM_subst, evalM_emb] at hq
      have hq_eq : q = kpairV M0 (intNegV M0 u) v := (ev_kpair M0 q _ v).mp (by
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hq
        funext i; fin_cases i <;> rfl)
      subst hq_eq
      exact hqmem
    · intro hmem
      refine ⟨intNegV M0 u, ?_, kpairV M0 (intNegV M0 u) v, ?_, hmem⟩
      · change evalM M0.mem (intNegV M0 u :> v :> u :> p :> ![]) ε
          ((Rewriting.emb intNegFormula) ⇜ ![#0, #2])
        rw [evalM_subst, evalM_emb]
        refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mpr ((ev_intNeg_iff M0 hu _).mpr rfl)
        funext i; fin_cases i <;> rfl
      · change evalM M0.mem (kpairV M0 (intNegV M0 u) v :> intNegV M0 u :> v :> u :> p :> ![]) ε
          ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2])
        rw [evalM_subst, evalM_emb]
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
          ((ev_kpair M0 (kpairV M0 (intNegV M0 u) v) (intNegV M0 u) v).mpr rfl)
        funext i; fin_cases i <;> rfl

noncomputable def flipTapeV (g : M0.V) : M0.V := (exists_flipTapeV M0 g).choose

lemma mem_flipTapeV {g p : M0.V} :
    M0.mem p (flipTapeV M0 g) ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      ∃ u : M0.V, M0.mem u (intSetV M0) ∧
        ∃ v : M0.V, M0.mem v (vnNatV M0 2) ∧
          p = kpairV M0 u v ∧ M0.mem (kpairV M0 (intNegV M0 u) v) g :=
  (exists_flipTapeV M0 g).choose_spec p

lemma flipTapeV_mem_funs {g : M0.V} (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2))) :
    M0.mem (flipTapeV M0 g) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_flipTapeV M0).mp hp).1, fun u hu => ?_⟩
  obtain ⟨v, hv, hvuniq⟩ := huniq (intNegV M0 u) (intNegV_mem M0 hu)
  have hv2 : M0.mem v (vnNatV M0 2) := ((kpairV_mem_prodV M0).mp (hsub _ hv)).2
  refine ⟨v, (mem_flipTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hu, hv2⟩, u, hu, v, hv2, rfl, hv⟩, ?_⟩
  intro y hy
  obtain ⟨_, u', _, v', _, heq, hmem⟩ := (mem_flipTapeV M0).mp hy
  obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
  exact hvuniq y hmem

lemma flipTapeV_app {g u : M0.V} (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (flipTapeV M0 g) u = zfcAppV M0 g (intNegV M0 u) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  obtain ⟨v, hv, _⟩ := huniq (intNegV M0 u) (intNegV_mem M0 hu)
  have hv2 : M0.mem v (vnNatV M0 2) := ((kpairV_mem_prodV M0).mp (hsub _ hv)).2
  rw [zfcAppV_of_mem_funs M0 hg (intNegV_mem M0 hu) hv]
  exact zfcAppV_of_mem_funs M0 (flipTapeV_mem_funs M0 hg) hu
    ((mem_flipTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hu, hv2⟩, u, hu, v, hv2, rfl, hv⟩)

/- Total `nextStepV` on ALL of `cfgSetV M0 (n + 1)` and `not_halts_of_invariant` -/

lemma ev_nextConfig_total {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (hq : qCode < n + 1) (pos g : M0.V)
    (hpos : M0.mem pos (intSetV M0)) (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcAppV M0 g pos = vnNatV M0 symCode)
    (z' : M0.V) :
    let z0 := kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)
    let o := transLookup M qCode symCode
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    let g' := updateTapeV M0 g pos (vnNatV M0 o.2.1)
    mEv M0 ![z', z0] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) ↔
      z' = kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g') := by
  intro z0 o pos' g'
  have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
    dsimp only [o, transLookup]
    by_cases hqn : qCode < n
    · rw [dif_pos hqn, dif_pos hs]
      exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
    · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hs, by decide⟩
  have hz0 : M0.mem z0 (cfgSetV M0 (n + 1)) :=
    (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hq, (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
  have hpos' : M0.mem pos' (intSetV M0) := by
    dsimp only [pos']; split_ifs
    · exact intPredV_mem M0 hpos
    · exact hpos
    · exact intSuccV_mem M0 hpos
  have hg' : M0.mem g' (funsV M0 (intSetV M0) (vnNatV M0 2)) :=
    updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
  have hz1 : M0.mem (kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g')) (cfgSetV M0 (n + 1)) :=
    (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨hpos', hg'⟩⟩
  let tVal := kpairV M0 (vnNatV M0 o.1) (kpairV M0 (vnNatV M0 o.2.1) (vnNatV M0 o.2.2))
  have htVal_eq : zfcAppV M0 (instrTableV M0 M)
      (kpairV M0 (pi1V M0 z0) (zfcAppV M0 (pi2V M0 (pi2V M0 z0)) (pi1V M0 (pi2V M0 z0)))) = tVal := by
    dsimp only [z0, tVal]
    rw [pi1V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, hsym]
    exact instrTableV_app M0 M qCode symCode hq hs
  unfold Constant14.nextConfig
  rw [mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 z' z0 _) (et_const0 M0 (dc_configSet M0 (n + 1)) _),
      ev_faf_mem M0 (et_bvar1 M0 z' _) (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  simp only [hz0, true_and]
  rw [mEv_exs]
  refine (and_congr Iff.rfl (exists_congr fun t => (?_ : _ ↔
      (t = tVal ∧
       pi1V M0 z' = pi1V M0 t ∧
       ((pi2V M0 (pi2V M0 t) = vnNatV M0 0 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerPred.dfn) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 1 ∧ pi1V M0 (pi2V M0 z') = pi1V M0 (pi2V M0 z0)) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 2 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerSucc.dfn)) ∧
       zfcAppV M0 (pi2V M0 (pi2V M0 z')) (pi1V M0 (pi2V M0 z0)) = pi1V M0 (pi2V M0 t) ∧
       ∀ u : M0.V, M0.mem u (intSetV M0) → u ≠ pi1V M0 (pi2V M0 z0) →
         zfcAppV M0 (pi2V M0 (pi2V M0 z')) u = zfcAppV M0 (pi2V M0 (pi2V M0 z0)) u)))).trans ?_
  · rw [mEv_and, mEv_and, mEv_and, mEv_and]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [ev_faf_eq M0 (et_bvar1 M0 t _)
        (et_comp2 M0 (ev_value M0) (et_const0 M0 (dc_instructionTable M0 M) _)
          (et_comp2 M0 (ev_kpair M0)
            (et_comp1 M0 (ev_pi1 M0) (et_bvar4 M0 _ t z' z0 _))
            (et_comp2 M0 (ev_value M0)
              (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))),
        htVal_eq]
    · exact ev_faf_eq M0
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 t z' _))
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 _ t _))
    · rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and]
      refine or_congr
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
            (et_const0 M0 (dc_numeral M0 0) _))
          (ev_nest2 M0 Constant14.integerPred.dfn
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _)))))
        (or_congr
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 1) _))
            (ev_faf_eq M0
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 2) _))
            (ev_nest2 M0 Constant14.integerSucc.dfn
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))))
    · exact ev_faf_eq M0
        (et_comp2 M0 (ev_value M0)
          (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))
        (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 _ t _)))
    · rw [ev_faf_ball M0 (et_const0 M0 (dc_integers M0) _)]
      refine forall₂_congr fun u _ => ?_
      rw [mEv_imp]
      exact imp_congr
        (ev_faf_ne M0 (et_bvar1 M0 u _)
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _))))
        (ev_faf_eq M0
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 u (intSetV M0) t z' _)))
            (et_bvar1 M0 u _))
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _)))
            (et_bvar2 M0 _ u _)))
  · constructor
    · rintro ⟨hz', t, rfl, hq_eq, hdir, hwr, hrest⟩
      obtain ⟨s2, _, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hz'
      obtain ⟨p2, _, g2, hg2, rfl⟩ := (mem_prodV M0).mp hp_tail
      dsimp only [z0, tVal] at hq_eq hdir hwr hrest
      rw [pi1V_kpairV, pi1V_kpairV] at hq_eq
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hdir
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hwr
      simp only [pi2V_kpairV, pi1V_kpairV] at hrest
      rw [hq_eq]
      congr 1; congr 1
      · have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h02 : vnNatV M0 0 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h01, h02, false_and, or_false] at hdir
          rw [ev_integerPred_iff M0 hpos] at hdir
          simpa [pos', hdv] using hdir
        · have h10 : vnNatV M0 1 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h12 : vnNatV M0 1 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h10, h12, false_and, false_or, or_false] at hdir
          simpa [pos', hdv] using hdir
        · have h20 : vnNatV M0 2 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h21 : vnNatV M0 2 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h20, h21, false_and, false_or] at hdir
          rw [ev_integerSucc_iff M0 hpos] at hdir
          simpa [pos', hdv] using hdir
      · refine funsV_ext M0 hg2 hg' fun u hu => ?_
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hu]
        by_cases hup : u = pos
        · subst hup; rw [if_pos rfl, hwr]
        · rw [if_neg hup, hrest u hu hup]
    · rintro rfl
      refine ⟨hz1, tVal, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [tVal]; rw [pi1V_kpairV, pi1V_kpairV]
      · dsimp only [z0, tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · left; refine ⟨rfl, ?_⟩
          rw [ev_integerPred_iff M0 hpos]; simp [pos', hdv]
        · right; left; refine ⟨rfl, ?_⟩
          simp [pos', hdv]
        · right; right; refine ⟨rfl, ?_⟩
          rw [ev_integerSucc_iff M0 hpos]; simp [pos', hdv]
      · dsimp only [z0, tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hpos, if_pos rfl]
      · intro u hu hne
        dsimp only [z0] at hne ⊢
        rw [pi2V_kpairV, pi1V_kpairV] at hne
        simp only [pi2V_kpairV]
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hu, if_neg hne]

lemma nextStepV_mem_funs {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    M0.mem (nextStepV M0 M) (funsV M0 (cfgSetV M0 (n + 1)) (cfgSetV M0 (n + 1))) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨z, hz, z', hz', rfl, _⟩ := (mem_nextStepV M0 M).mp he
    exact (kpairV_mem_prodV M0).mpr ⟨hz, hz'⟩
  · intro z hz
    obtain ⟨s, hs, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hz
    obtain ⟨qCode, hq, rfl⟩ := (mem_vnNatV_iff M0).mp hs
    obtain ⟨pos, hpos, g, hg, rfl⟩ := (mem_prodV M0).mp hp_tail
    obtain ⟨symCode, hsym_lt, hsym⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    let o := transLookup M qCode symCode
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hsym_lt]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hsym_lt⟩
      · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hsym_lt, by decide⟩
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    let g' := updateTapeV M0 g pos (vnNatV M0 o.2.1)
    let z' := kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g')
    have hz' : M0.mem z' (cfgSetV M0 (n + 1)) := by
      refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pos']; split_ifs
        · exact intPredV_mem M0 hpos
        · exact hpos
        · exact intSuccV_mem M0 hpos
      · exact updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
    refine ⟨z', ?_, ?_⟩
    · exact (mem_nextStepV M0 M).mpr ⟨_, hz, z', hz', rfl,
        (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hsym_lt hsym z').mpr rfl⟩
    · intro y hy
      obtain ⟨z1, _, z2, _, heq, hnc⟩ := (mem_nextStepV M0 M).mp hy
      obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
      exact (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hsym_lt hsym y).mp hnc

lemma zfcAppV_nextStepV_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (hq : qCode < n + 1) (pos g : M0.V)
    (hpos : M0.mem pos (intSetV M0)) (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcAppV M0 g pos = vnNatV M0 symCode) :
    let o := transLookup M qCode symCode
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    zfcAppV M0 (nextStepV M0 M) (kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)) =
      kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' (updateTapeV M0 g pos (vnNatV M0 o.2.1))) := by
  intro o pos'
  apply zfcAppV_of_unique M0
  intro y
  rw [mem_nextStepV]
  constructor
  · rintro ⟨z, _, z', _, heq, hnc⟩
    obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
    exact (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hs hsym y).mp hnc
  · rintro rfl
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hs]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
      · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hs, by decide⟩
    have hz0 : M0.mem (kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)) (cfgSetV M0 (n + 1)) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hq, (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
    have hz1 : M0.mem (kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' (updateTapeV M0 g pos (vnNatV M0 o.2.1))))
        (cfgSetV M0 (n + 1)) := by
      refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pos']; split_ifs
        · exact intPredV_mem M0 hpos
        · exact hpos
        · exact intSuccV_mem M0 hpos
      · exact updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
    exact ⟨_, hz0, _, hz1, rfl,
      (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hs hsym _).mpr rfl⟩

lemma ev_IsFunction (f : M0.V) :
    mEv M0 ![f] SetTheory.IsFunction.dfn ↔ ∃ X Y : M0.V, M0.mem f (funsV M0 X Y) := by
  unfold SetTheory.IsFunction.dfn
  change mEv M0 ![f] (∃¹ ∃¹ _) ↔ _
  rw [mEv_exs]
  refine exists_congr fun X => ?_
  rw [mEv_exs]
  refine exists_congr fun Y => ?_
  exact ev_faf_mem M0 (et_bvar3 M0 Y X f _)
    (et_comp2 M0 (ev_function M0) (et_bvar2 M0 _ Y _) (et_bvar3 M0 _ Y X _))

def HasNonHaltingInvariant {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : Prop :=
  ∃ A : M0.V,
    M0.mem (simCfgV M0 M 0) A ∧
    (∀ y : M0.V, M0.mem y A → M0.mem (zfcAppV M0 (nextStepV M0 M) y) A) ∧
    (∀ y : M0.V, M0.mem y A → pi1V M0 y ≠ vnNatV M0 n)

lemma not_halts_of_invariant {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (hInv : HasNonHaltingInvariant M0 M) :
    ¬ evalM M0.mem Fin.elim0 Empty.elim (Constant14.halts M) := by
  obtain ⟨A, hA0, hAstep, hAnohalt⟩ := hInv
  let Fstep := nextStepV M0 M
  let x0 := simCfgV M0 M 0
  -- Construct `O` by separation on `A`
  let φO : SetTheorySemiproposition 1 :=
    ∀¹ ((Semiformula.rel Language.Set.Rel.mem ![&1, #0] ⋏
         Semiformula.ballMem (#0)
           (∃¹ ((Rew.subst ![#0, &0, #1] ▹ Rewriting.emb SetTheory.value.dfn) ⋏
             Semiformula.rel Language.Set.Rel.mem ![#0, #2]))) 🡒
        Semiformula.rel Language.Set.Rel.mem ![#1, #0])
  let ε : ℕ → M0.V := fun k => if k = 0 then Fstep else x0
  obtain ⟨O, hO⟩ := sepV M0 A φO ε
  have hO_iff : ∀ z : M0.V, M0.mem z O ↔
      ∀ B : M0.V, (M0.mem x0 B ∧ ∀ y : M0.V, M0.mem y B → M0.mem (zfcAppV M0 Fstep y) B) →
        M0.mem z B := by
    intro z
    rw [hO z]
    have hφ : evalM M0.mem ![z] ε φO ↔
        ∀ B : M0.V, (M0.mem x0 B ∧ ∀ y : M0.V, M0.mem y B → M0.mem (zfcAppV M0 Fstep y) B) →
          M0.mem z B := by
      dsimp only [φO]
      rw [evalM_all]
      refine forall_congr' fun B => ?_
      rw [evalM_imp, evalM_and, evalM_ballMem]
      refine imp_congr (and_congr Iff.rfl (forall₂_congr fun y _ => ?_)) Iff.rfl
      rw [evalM_exs]
      constructor
      · rintro ⟨v, hv1, hv2⟩
        change evalM M0.mem (v :> y :> B :> z :> ![]) ε
          ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, &0, #1]) at hv1
        rw [evalM_subst, evalM_emb] at hv1
        have hveq : v = zfcAppV M0 Fstep y := (ev_value M0 v Fstep y).mp (by
          refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mp hv1
          funext i; fin_cases i <;> rfl)
        rwa [hveq] at hv2
      · intro hmem
        refine ⟨zfcAppV M0 Fstep y, ?_, hmem⟩
        change evalM M0.mem (zfcAppV M0 Fstep y :> y :> B :> z :> ![]) ε
          ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, &0, #1])
        rw [evalM_subst, evalM_emb]
        refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mpr ((ev_value M0 _ Fstep y).mpr rfl)
        funext i; fin_cases i <;> rfl
    rw [hφ]
    exact ⟨And.right, fun hall => ⟨hall A ⟨hA0, hAstep⟩, hall⟩⟩
  have hO_orbit : mEv M0 ![O, Fstep, x0] Constant14.orbit := by
    unfold Constant14.orbit
    rw [mEv_and]
    refine ⟨?_, ?_⟩
    · rw [ev_nest1 M0 SetTheory.IsFunction.dfn (et_bvar2 M0 O Fstep _), ev_IsFunction]
      exact ⟨cfgSetV M0 (n + 1), cfgSetV M0 (n + 1), nextStepV_mem_funs M0 M⟩
    · rw [mEv_all]
      intro z
      rw [mEv_iff, ev_faf_mem M0 (et_bvar1 M0 z _) (et_bvar3 M0 _ z O _), mEv_all, hO_iff z]
      refine forall_congr' fun B => ?_
      rw [mEv_imp, mEv_and]
      refine imp_congr (and_congr ?_ ?_) (ev_faf_mem M0 (et_bvar2 M0 B z _) (et_bvar2 M0 _ B _)).symm
      · exact (ev_faf_mem M0 (et_bvar5 M0 B z O Fstep x0 _) (et_bvar2 M0 _ B _)).symm
      · rw [ev_faf_ball M0 (et_bvar1 M0 B _)]
        refine forall₂_congr fun y _ => ?_
        exact (ev_faf_mem M0
          (et_comp2 M0 (ev_value M0) (et_bvar6 M0 y B B z O Fstep _) (et_bvar1 M0 y _))
          (et_bvar4 M0 _ y B B _)).symm
  intro hhalts
  change mEv M0 (Fin.elim0 : Fin 0 → M0.V) (Constant14.halts M) at hhalts
  rw [mEv_e0 M0 (Fin.elim0 : Fin 0 → M0.V) ![]] at hhalts
  unfold Constant14.halts at hhalts
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_integers M0) ![])] at hhalts
  obtain ⟨m, _, hm_body⟩ := hhalts
  rw [ev_faf_bexs M0
    (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _))] at hm_body
  obtain ⟨g, _, hg_body⟩ := hm_body
  let target := kpairV M0 (vnNatV M0 n) (kpairV M0 m g)
  have htarget : EvalTermAt M0 (g :> funsV M0 (intSetV M0) (vnNatV M0 2) :> m :> intSetV M0 :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      target :=
    et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 n) _)
      (et_comp2 M0 (ev_kpair M0) (et_bvar3 M0 g _ m _) (et_bvar1 M0 g _))
  rw [mEv_all] at hg_body
  have hv1 := (mEv_imp M0 _ _ _).mp (hg_body target) ((htarget target).mpr rfl)
  rw [mEv_all] at hv1
  have hO_nest : mEv M0 (O :> target :> g :> funsV M0 (intSetV M0) (vnNatV M0 2) :> m :> intSetV M0 :> ![])
      (Semiformula.nestFormulaeFunc Constant14.orbit
        (Semiformula.nestFormulaeFunc (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) ![] :>
          Semiformula.nestFormulaeFunc Constant14.initialConfig ![] :> ![])) := by
    rw [ev_nestFunc2_raw M0 Constant14.orbit
      (et_const0 M0 (dc_nextStep M0 M) _) (et_const0 M0 (dc_initialConfig M0 M) _) O]
    exact hO_orbit
  have hmem_O : M0.mem target O := (mEv_imp M0 _ _ _).mp (hv1 O) hO_nest
  have hmem_A : M0.mem target A := ((hO target).mp hmem_O).1
  exact hAnohalt target hmem_A (pi1V_kpairV M0 _ _)

end ModelBridge

end C14H2


namespace C14H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver C14Completeness C14Stage2 BeaverBound
open scoped Classical

/- ## Part 5: Formula Helpers and the 4 `BeaverBound` ZFC-Invariant Bridges -/

def bvarEqNum {m : ℕ} (qIdx : Fin m) (k : ℕ) : SetTheorySemiproposition m :=
  Rew.subst ![#qIdx] ▹ Rewriting.emb (Constant14.numeral k)

def appEqNum {m : ℕ} (fIdx uIdx : Fin m) (k : ℕ) : SetTheorySemiproposition m :=
  ∃¹ ((Rew.subst ![#0] ▹ Rewriting.emb (Constant14.numeral k)) ⋏
      (Rew.subst ![#0, #(fIdx.succ), #(uIdx.succ)] ▹ Rewriting.emb SetTheory.value.dfn))

def numMemApp {m : ℕ} (fIdx uIdx : Fin m) (k : ℕ) : SetTheorySemiproposition m :=
  ∃¹ ((Rew.subst ![#0] ▹ Rewriting.emb (Constant14.numeral k)) ⋏
      (∃¹ ((Rew.subst ![#0, #(fIdx.succ.succ), #(uIdx.succ.succ)] ▹ Rewriting.emb SetTheory.value.dfn) ⋏
           Semiformula.rel Language.Set.Rel.mem ![#1, #0])))

section Bridges

variable (M0 : ZFCModel)

lemma evalM_bvarEqNum {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (qIdx : Fin m) (k : ℕ) :
    evalM M0.mem e ε (bvarEqNum qIdx k) ↔ e qIdx = vnNatV M0 k := by
  change evalM M0.mem e ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#qIdx]) ↔ _
  rw [evalM_subst, evalM_emb]
  refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).trans (dc_numeral M0 k (e qIdx))
  funext i; fin_cases i; rfl

lemma evalM_appEqNum {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (fIdx uIdx : Fin m) (k : ℕ) :
    evalM M0.mem e ε (appEqNum fIdx uIdx k) ↔ zfcAppV M0 (e fIdx) (e uIdx) = vnNatV M0 k := by
  unfold appEqNum
  rw [evalM_exs]
  constructor
  · rintro ⟨v, hv1, hv2⟩
    change evalM M0.mem (v :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0]) at hv1
    rw [evalM_subst, evalM_emb] at hv1
    have hvk : v = vnNatV M0 k := (dc_numeral M0 k v).mp (by
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mp hv1
      funext i; fin_cases i; rfl)
    change evalM M0.mem (v :> e) ε
      ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ), #(uIdx.succ)]) at hv2
    rw [evalM_subst, evalM_emb] at hv2
    have hva : v = zfcAppV M0 (e fIdx) (e uIdx) := (ev_value M0 v (e fIdx) (e uIdx)).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mp hv2
      funext i; fin_cases i <;> rfl)
    exact hva.symm.trans hvk
  · intro heq
    refine ⟨vnNatV M0 k, ?_, ?_⟩
    · change evalM M0.mem (vnNatV M0 k :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mpr ((dc_numeral M0 k _).mpr rfl)
      funext i; fin_cases i; rfl
    · change evalM M0.mem (vnNatV M0 k :> e) ε
        ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ), #(uIdx.succ)])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mpr
        ((ev_value M0 _ (e fIdx) (e uIdx)).mpr heq.symm)
      funext i; fin_cases i <;> rfl

lemma evalM_numMemApp {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (fIdx uIdx : Fin m) (k : ℕ) :
    evalM M0.mem e ε (numMemApp fIdx uIdx k) ↔
      M0.mem (vnNatV M0 k) (zfcAppV M0 (e fIdx) (e uIdx)) := by
  unfold numMemApp
  rw [evalM_exs]
  constructor
  · rintro ⟨c, hc1, hc2⟩
    change evalM M0.mem (c :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0]) at hc1
    rw [evalM_subst, evalM_emb] at hc1
    have hck : c = vnNatV M0 k := (dc_numeral M0 k c).mp (by
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mp hc1
      funext i; fin_cases i; rfl)
    subst hck
    change evalM M0.mem (vnNatV M0 k :> e) ε _ at hc2
    rw [evalM_exs] at hc2
    rcases hc2 with ⟨val, hval1, hval2⟩
    change evalM M0.mem (val :> vnNatV M0 k :> e) ε
      ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ.succ), #(uIdx.succ.succ)]) at hval1
    rw [evalM_subst, evalM_emb] at hval1
    have hva : val = zfcAppV M0 (e fIdx) (e uIdx) := (ev_value M0 val (e fIdx) (e uIdx)).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mp hval1
      funext i; fin_cases i <;> rfl)
    subst hva
    exact hval2
  · intro hmem
    refine ⟨vnNatV M0 k, ?_, ?_⟩
    · change evalM M0.mem (vnNatV M0 k :> e) ε ((Rewriting.emb (Constant14.numeral k)) ⇜ ![#0])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem (Constant14.numeral k) ?_ rfl).mpr ((dc_numeral M0 k _).mpr rfl)
      funext i; fin_cases i; rfl
    · change evalM M0.mem (vnNatV M0 k :> e) ε _
      rw [evalM_exs]
      refine ⟨zfcAppV M0 (e fIdx) (e uIdx), ?_, hmem⟩
      change evalM M0.mem (zfcAppV M0 (e fIdx) (e uIdx) :> vnNatV M0 k :> e) ε
        ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, #(fIdx.succ.succ), #(uIdx.succ.succ)])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mpr
        ((ev_value M0 _ (e fIdx) (e uIdx)).mpr rfl)
      funext i; fin_cases i <;> rfl

lemma evalM_kpair3 {m : ℕ} (e : Fin m → M0.V) (ε : ℕ → M0.V) (zIdx qIdx posIdx gIdx : Fin m) :
    evalM M0.mem e ε
      (∃¹ ((Rew.subst ![#0, #(posIdx.succ), #(gIdx.succ)] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
           (Rew.subst ![#(zIdx.succ), #(qIdx.succ), #0] ▹ Rewriting.emb SetTheory.kpair.dfn))) ↔
      e zIdx = kpairV M0 (e qIdx) (kpairV M0 (e posIdx) (e gIdx)) := by
  rw [evalM_exs]
  constructor
  · rintro ⟨pg, h1, h2⟩
    change evalM M0.mem (pg :> e) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #(posIdx.succ), #(gIdx.succ)]) at h1
    rw [evalM_subst, evalM_emb] at h1
    have hpg : pg = kpairV M0 (e posIdx) (e gIdx) := (ev_kpair M0 pg (e posIdx) (e gIdx)).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp h1
      funext i; fin_cases i <;> rfl)
    subst hpg
    change evalM M0.mem (kpairV M0 (e posIdx) (e gIdx) :> e) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#(zIdx.succ), #(qIdx.succ), #0]) at h2
    rw [evalM_subst, evalM_emb] at h2
    exact (ev_kpair M0 (e zIdx) (e qIdx) _).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp h2
      funext i; fin_cases i <;> rfl)
  · intro heq
    refine ⟨kpairV M0 (e posIdx) (e gIdx), ?_, ?_⟩
    · change evalM M0.mem (kpairV M0 (e posIdx) (e gIdx) :> e) ε
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #(posIdx.succ), #(gIdx.succ)])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
        ((ev_kpair M0 (kpairV M0 (e posIdx) (e gIdx)) (e posIdx) (e gIdx)).mpr rfl)
      funext i; fin_cases i <;> rfl
    · change evalM M0.mem (kpairV M0 (e posIdx) (e gIdx) :> e) ε
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#(zIdx.succ), #(qIdx.succ), #0])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
        ((ev_kpair M0 (e zIdx) (e qIdx) (kpairV M0 (e posIdx) (e gIdx))).mpr heq)
      funext i; fin_cases i <;> rfl

lemma transLookup_of_ongoing {n : ℕ} [NeZero n] {M : Machine (Fin 2) (Fin n)}
    {q : Fin n} {a : Fin 2} {m : Move n} (h : ongoing M (q, a) = some m) :
    transLookup M q.val a.val = (m.state.val, m.write.val, if m.left then 0 else 2) := by
  have hc := ongoing_command M (q, a) m h
  dsimp only [transLookup, Constant14.transitionCode]
  rw [dif_pos q.isLt, dif_pos a.isLt]
  change (match M q a with
    | some (q', stmt) => (Constant14.stateCode q', stmt.symbol.val, Constant14.directionCode (some stmt.dir))
    | none => (n, a.val, Constant14.directionCode none)) = _
  rw [hc]
  rcases m with ⟨qm, wm, dm⟩
  cases dm <;> rfl

/- Bridge 1: No holes -/

lemma no_holes_invariant {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (h0 : (holes tb).card = 0) :
    HasNonHaltingInvariant M0 M := by
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb SetTheory.kpair.π₁.dfn) ⋏
        Semiformula.rel Language.Set.Rel.mem ![#0, &0])
  obtain ⟨A, hA⟩ := sepV M0 (cfgSetV M0 (n + 1)) φ (fun _ => vnNatV M0 n)
  have hA_iff : ∀ z : M0.V, M0.mem z A ↔
      M0.mem z (cfgSetV M0 (n + 1)) ∧ M0.mem (pi1V M0 z) (vnNatV M0 n) := by
    intro z
    rw [hA z]
    refine and_congr Iff.rfl ?_
    dsimp only [φ]
    rw [evalM_exs]
    constructor
    · rintro ⟨s, hs1, hs2⟩
      change evalM M0.mem (s :> z :> ![]) _
        ((Rewriting.emb SetTheory.kpair.π₁.dfn) ⇜ ![#0, #1]) at hs1
      rw [evalM_subst, evalM_emb] at hs1
      have hseq : s = pi1V M0 z := (ev_pi1 M0 s z).mp (by
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.π₁.dfn ?_ rfl).mp hs1
        funext i; fin_cases i <;> rfl)
      rwa [hseq] at hs2
    · intro hmem
      refine ⟨pi1V M0 z, ?_, hmem⟩
      change evalM M0.mem (pi1V M0 z :> z :> ![]) _
        ((Rewriting.emb SetTheory.kpair.π₁.dfn) ⇜ ![#0, #1])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.π₁.dfn ?_ rfl).mpr ((ev_pi1 M0 _ z).mpr rfl)
      funext i; fin_cases i <;> rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hA_iff]
    refine ⟨simCfgV_mem M0 M 0, ?_⟩
    dsimp only [simCfgV, Function.iterate_zero, id_eq, extInit, Constant14.stateCode]
    rw [pi1V_kpairV]
    exact vnNatV_lt_mem M0 (Nat.pos_of_ne_zero (NeZero.ne n))
  · intro y hy
    obtain ⟨hycfg, hypi⟩ := (hA_iff y).mp hy
    obtain ⟨s, _, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hycfg
    obtain ⟨pos, hpos, g, hg, rfl⟩ := (mem_prodV M0).mp hp_tail
    rw [pi1V_kpairV] at hypi
    obtain ⟨qCode, hq, rfl⟩ := (mem_vnNatV_iff M0).mp hypi
    obtain ⟨symCode, hsym_lt, hsym⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    have hget_ne : tb.get (⟨qCode, hq⟩, ⟨symCode, hsym_lt⟩) ≠ none := by
      intro hnone
      have hmem : (⟨qCode, hq⟩, ⟨symCode, hsym_lt⟩) ∈ holes tb := by simp [holes, hnone]
      have hpos_card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    obtain ⟨m, hm_get⟩ := Option.ne_none_iff_exists'.mp hget_ne
    have hong := hm _ _ hm_get
    have hlu := transLookup_of_ongoing hong
    rw [zfcAppV_nextStepV_cfg M0 M qCode (Nat.lt_succ_of_lt hq) pos g hpos hg symCode hsym_lt hsym]
    rw [hlu, hA_iff]
    refine ⟨?_, ?_⟩
    · refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt m.state.isLt),
        (kpairV_mem_prodV M0).mpr ⟨?_, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt)⟩⟩
      cases m.left <;> simp [intPredV_mem M0 hpos, intSuccV_mem M0 hpos]
    · rw [pi1V_kpairV]
      exact vnNatV_lt_mem M0 m.state.isLt
  · intro y hy heq
    have hmem := ((hA_iff y).mp hy).2
    rw [heq] at hmem
    exact irreflV M0 _ hmem

/- Bridge 2: `BeaverBound.Certificate` (non-mirrored) -/

lemma cert_invariant {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} {cert : Certificate n}
    (hm : Matches M tb) (hb : checkBlank cert = true) (hchk : checkMachine tb cert = true) :
    HasNonHaltingInvariant M0 M := by
  let D := cert.dfa
  let W := n * D.size + 1
  let P_W := powersetV M0 (vnNatV M0 W)
  let F_L := funsV M0 (intSetV M0) (vnNatV M0 D.size)
  let F_S := funsV M0 (intSetV M0) P_W
  let F_g := funsV M0 (intSetV M0) (vnNatV M0 2)
  let φLeft : SetTheorySemiproposition 6 :=
    Semiformula.ballMem (&0)
      ((Rew.subst ![#0, #4] ▹ Rewriting.emb intLtFormula) 🡒
        (∀¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb Constant14.integerSucc.dfn) 🡒
          bigAnd ((List.finRange 2).flatMap fun a => (List.finRange D.size).map fun l =>
            ((appEqNum 4 1 a.val ⋏ appEqNum 3 1 l.val) 🡒 appEqNum 3 0 (D.next a l).val)))))
  let φRight : SetTheorySemiproposition 6 :=
    Semiformula.ballMem (&0)
      ((Semiformula.rel Language.Set.Rel.eq ![#4, #0] ⋎
          (Rew.subst ![#4, #0] ▹ Rewriting.emb intLtFormula)) 🡒
        (∼(numMemApp 1 0 (n * D.size)) ⋏
          (∀¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb Constant14.integerSucc.dfn) 🡒
            bigAnd ((List.finRange 2).flatMap fun a => (nodes cert).flatMap fun p =>
              ((nodes cert).filter fun r => cert.edge p a r).map fun r =>
                ((appEqNum 4 1 a.val ⋏ numMemApp 2 1 (nodeId cert p)) 🡒
                  numMemApp 2 0 (nodeId cert r)))))))
  let φHead : SetTheorySemiproposition 6 :=
    bigAnd ((List.finRange n).flatMap fun qf => (List.finRange D.size).map fun l =>
      ((bvarEqNum 4 qf.val ⋏ appEqNum 1 3 l.val) 🡒 numMemApp 0 3 (nodeId cert (some (qf, l)))))
  let φPair : SetTheorySemiproposition 6 :=
    ∃¹ ((Rew.subst ![#0, #4, #3] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
        (Rew.subst ![#6, #5, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&4)
      (Semiformula.bexsMem (&0)
        (Semiformula.bexsMem (&1)
          (Semiformula.bexsMem (&2)
            (Semiformula.bexsMem (&3)
              (φPair ⋏ φLeft ⋏ φRight ⋏ φHead)))))
  let ε : ℕ → M0.V := fun k =>
    if k = 0 then intSetV M0 else if k = 1 then F_g else if k = 2 then F_L else if k = 3 then F_S else vnNatV M0 n
  obtain ⟨A, hA⟩ := sepV M0 (cfgSetV M0 (n + 1)) φ ε
  -- Helper characterization of `z ∈ A`
  have hA_iff : ∀ z : M0.V, M0.mem z A ↔
      ∃ (q : Fin n) (pos g L S : M0.V),
        M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧ M0.mem L F_L ∧ M0.mem S F_S ∧
        z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
        (∀ u : M0.V, M0.mem u (intSetV M0) → intLtV M0 u pos →
          ∀ (a : Fin 2) (l : Fin D.size),
            zfcAppV M0 g u = vnNatV M0 a.val → zfcAppV M0 L u = vnNatV M0 l.val →
              zfcAppV M0 L (intSuccV M0 u) = vnNatV M0 (D.next a l).val) ∧
        (∀ u : M0.V, M0.mem u (intSetV M0) → intLeV M0 pos u →
          ¬ M0.mem (vnNatV M0 (n * D.size)) (zfcAppV M0 S u) ∧
          ∀ (a : Fin 2) (p r : Node cert), cert.edge p a r = true →
            zfcAppV M0 g u = vnNatV M0 a.val →
            M0.mem (vnNatV M0 (nodeId cert p)) (zfcAppV M0 S u) →
              M0.mem (vnNatV M0 (nodeId cert r)) (zfcAppV M0 S (intSuccV M0 u))) ∧
        (∀ (l : Fin D.size), zfcAppV M0 L pos = vnNatV M0 l.val →
          M0.mem (vnNatV M0 (nodeId cert (some (q, l)))) (zfcAppV M0 S pos)) := by
    intro z
    rw [hA z]
    have hφ_iff : evalM M0.mem ![z] ε φ ↔
        ∃ (q : Fin n) (pos g L S : M0.V),
          M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧ M0.mem L F_L ∧ M0.mem S F_S ∧
          z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
          (∀ u : M0.V, M0.mem u (intSetV M0) → intLtV M0 u pos →
            ∀ (a : Fin 2) (l : Fin D.size),
              zfcAppV M0 g u = vnNatV M0 a.val → zfcAppV M0 L u = vnNatV M0 l.val →
                zfcAppV M0 L (intSuccV M0 u) = vnNatV M0 (D.next a l).val) ∧
          (∀ u : M0.V, M0.mem u (intSetV M0) → intLeV M0 pos u →
            ¬ M0.mem (vnNatV M0 (n * D.size)) (zfcAppV M0 S u) ∧
            ∀ (a : Fin 2) (p r : Node cert), cert.edge p a r = true →
              zfcAppV M0 g u = vnNatV M0 a.val →
              M0.mem (vnNatV M0 (nodeId cert p)) (zfcAppV M0 S u) →
                M0.mem (vnNatV M0 (nodeId cert r)) (zfcAppV M0 S (intSuccV M0 u))) ∧
          (∀ (l : Fin D.size), zfcAppV M0 L pos = vnNatV M0 l.val →
            M0.mem (vnNatV M0 (nodeId cert (some (q, l)))) (zfcAppV M0 S pos)) := by
      dsimp only [φ]
      rw [evalM_bexsMem]
      let φAfterQ : SetTheorySemiproposition 2 :=
        Semiformula.bexsMem (&0)
          (Semiformula.bexsMem (&1)
            (Semiformula.bexsMem (&2)
              (Semiformula.bexsMem (&3)
                (φPair ⋏ φLeft ⋏ φRight ⋏ φHead))))
      have hq_step : (∃ qv : M0.V, M0.mem qv (vnNatV M0 n) ∧
            evalM M0.mem (qv :> z :> ![]) ε φAfterQ) ↔
          ∃ q : Fin n, evalM M0.mem (vnNatV M0 q.val :> z :> ![]) ε φAfterQ := by
        constructor
        · rintro ⟨qv, hqv, h⟩
          obtain ⟨k, hk, rfl⟩ := (mem_vnNatV_iff M0).mp hqv
          exact ⟨⟨k, hk⟩, h⟩
        · rintro ⟨q, h⟩
          exact ⟨vnNatV M0 q.val, vnNatV_lt_mem M0 q.isLt, h⟩
      refine hq_step.trans (exists_congr fun q => ?_)
      dsimp only [φAfterQ]
      rw [evalM_bexsMem]; refine exists_congr fun pos => ?_
      change (M0.mem pos (intSetV M0) ∧ _) ↔ _
      refine ⟨fun ⟨hpos, h⟩ => ?_, fun ⟨g, L, S, hpos, hg, hL, hS, rest⟩ => ⟨hpos, ?_⟩⟩
      · rw [evalM_bexsMem] at h; obtain ⟨g, hg, h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨L, hL, h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨S, hS, h⟩ := h
        rw [evalM_and, evalM_and, evalM_and] at h
        rcases h with ⟨h1, h2, h3, h4⟩
        refine ⟨g, L, S, hpos, hg, hL, hS, ?_, ?_, ?_, ?_⟩
        · exact (evalM_kpair3 M0 (S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 5 4 3 2).mp h1
        · intro u hu hlt a l hgu hLu
          dsimp only [φLeft] at h2
          rw [evalM_ballMem] at h2
          have hu2 := h2 u hu
          rw [evalM_imp] at hu2
          have hlt' : evalM M0.mem (u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              ((Rewriting.emb intLtFormula) ⇜ ![#0, #4]) := by
            rw [evalM_subst, evalM_emb]
            refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mpr ((ev_intLt M0 u pos).mpr hlt)
            funext i; fin_cases i <;> rfl
          have hu3 := hu2 hlt'
          rw [evalM_all] at hu3
          have hu4 := hu3 (intSuccV M0 u)
          rw [evalM_imp] at hu4
          have hsucc' : evalM M0.mem (intSuccV M0 u :> u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) := by
            rw [evalM_subst, evalM_emb]
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mpr
              ((ev_integerSucc_iff M0 hu _).mpr rfl)
            funext i; fin_cases i <;> rfl
          have hu5 := hu4 hsucc'
          rw [evalM_bigAnd] at hu5
          have hmem_list : (((appEqNum (m := 8) 4 1 a.val ⋏ appEqNum 3 1 l.val) 🡒
              appEqNum 3 0 (D.next a l).val)) ∈
              ((List.finRange 2).flatMap fun a => (List.finRange D.size).map fun l =>
                ((appEqNum (m := 8) 4 1 a.val ⋏ appEqNum 3 1 l.val) 🡒
                  appEqNum 3 0 (D.next a l).val)) := by
            rw [List.mem_flatMap]; exact ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
          have hitem := hu5 _ hmem_list
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_appEqNum, evalM_appEqNum] at hitem
          exact hitem ⟨hgu, hLu⟩
        · intro u hu hle
          dsimp only [φRight] at h3
          rw [evalM_ballMem] at h3
          have hu2 := h3 u hu
          rw [evalM_imp] at hu2
          have hle' : evalM M0.mem (u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              (Semiformula.rel Language.Set.Rel.eq ![#4, #0] ⋎
                (Rew.subst ![#4, #0] ▹ Rewriting.emb intLtFormula)) := by
            rw [evalM_or]
            rcases hle with rfl | hlt
            · exact Or.inl rfl
            · right
              change evalM M0.mem _ ε ((Rewriting.emb intLtFormula) ⇜ ![#4, #0])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mpr ((ev_intLt M0 pos u).mpr hlt)
              funext i; fin_cases i <;> rfl
          have ⟨hno, hu3⟩ := (evalM_and _ _ _ _).mp (hu2 hle')
          rw [evalM_not, evalM_numMemApp] at hno
          refine ⟨hno, fun a p r hedge hgu hpS => ?_⟩
          rw [evalM_all] at hu3
          have hu4 := hu3 (intSuccV M0 u)
          rw [evalM_imp] at hu4
          have hsucc' : evalM M0.mem (intSuccV M0 u :> u :> S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
              ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) := by
            rw [evalM_subst, evalM_emb]
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mpr
              ((ev_integerSucc_iff M0 hu _).mpr rfl)
            funext i; fin_cases i <;> rfl
          have hu5 := hu4 hsucc'
          rw [evalM_bigAnd] at hu5
          have hmem_p : p ∈ nodes cert := by
            rcases p with _ | ⟨pq, pl⟩ <;> simp [nodes]
          have hmem_r : r ∈ nodes cert := by
            rcases r with _ | ⟨rq, rl⟩ <;> simp [nodes]
          have hmem_list : (((appEqNum (m := 8) 4 1 a.val ⋏ numMemApp 2 1 (nodeId cert p)) 🡒
              numMemApp 2 0 (nodeId cert r))) ∈
              ((List.finRange 2).flatMap fun a => (nodes cert).flatMap fun p =>
                ((nodes cert).filter fun r => cert.edge p a r).map fun r =>
                  ((appEqNum (m := 8) 4 1 a.val ⋏ numMemApp 2 1 (nodeId cert p)) 🡒
                    numMemApp 2 0 (nodeId cert r))) := by
            rw [List.mem_flatMap]; refine ⟨a, List.mem_finRange a, ?_⟩
            rw [List.mem_flatMap]; refine ⟨p, hmem_p, ?_⟩
            rw [List.mem_map]; exact ⟨r, List.mem_filter.mpr ⟨hmem_r, hedge⟩, rfl⟩
          have hitem := hu5 _ hmem_list
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_numMemApp, evalM_numMemApp] at hitem
          exact hitem ⟨hgu, hpS⟩
        · intro l hLp
          dsimp only [φHead] at h4
          rw [evalM_bigAnd] at h4
          have hmem_list : (((bvarEqNum (m := 6) 4 q.val ⋏ appEqNum 1 3 l.val) 🡒
              numMemApp 0 3 (nodeId cert (some (q, l))))) ∈
              ((List.finRange n).flatMap fun qf => (List.finRange D.size).map fun l =>
                ((bvarEqNum (m := 6) 4 qf.val ⋏ appEqNum 1 3 l.val) 🡒
                  numMemApp 0 3 (nodeId cert (some (qf, l))))) := by
            rw [List.mem_flatMap]; exact ⟨q, List.mem_finRange q, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
          have hitem := h4 _ hmem_list
          rw [evalM_imp, evalM_and, evalM_bvarEqNum, evalM_appEqNum, evalM_numMemApp] at hitem
          exact hitem ⟨rfl, hLp⟩
      · rcases rest with ⟨hz_eq, hleft, hright, hhead⟩
        rw [evalM_bexsMem]; refine ⟨g, hg, ?_⟩
        rw [evalM_bexsMem]; refine ⟨L, hL, ?_⟩
        rw [evalM_bexsMem]; refine ⟨S, hS, ?_⟩
        rw [evalM_and, evalM_and, evalM_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (evalM_kpair3 M0 (S :> L :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 5 4 3 2).mpr hz_eq
        · dsimp only [φLeft]
          rw [evalM_ballMem]; intro u hu
          rw [evalM_imp]; intro hlt_raw
          have hlt : intLtV M0 u pos := (ev_intLt M0 u pos).mp (by
            change evalM M0.mem _ ε ((Rewriting.emb intLtFormula) ⇜ ![#0, #4]) at hlt_raw
            rw [evalM_subst, evalM_emb] at hlt_raw
            refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mp hlt_raw
            funext i; fin_cases i <;> rfl)
          rw [evalM_all]; intro u'
          rw [evalM_imp]; intro hsucc_raw
          have hu' : u' = intSuccV M0 u := (ev_integerSucc_iff M0 hu u').mp (by
            change evalM M0.mem _ ε ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) at hsucc_raw
            rw [evalM_subst, evalM_emb] at hsucc_raw
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mp hsucc_raw
            funext i; fin_cases i <;> rfl)
          subst hu'
          rw [evalM_bigAnd]; intro item hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨a, _, hitem⟩ := hitem
          rw [List.mem_map] at hitem; obtain ⟨l, _, rfl⟩ := hitem
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_appEqNum, evalM_appEqNum]
          rintro ⟨hgu, hLu⟩
          exact hleft u hu hlt a l hgu hLu
        · dsimp only [φRight]
          rw [evalM_ballMem]; intro u hu
          rw [evalM_imp]; intro hle_raw
          have hle : intLeV M0 pos u := by
            rw [evalM_or] at hle_raw
            rcases hle_raw with heq | hlt_raw
            · exact Or.inl heq
            · right
              change evalM M0.mem _ ε ((Rewriting.emb intLtFormula) ⇜ ![#4, #0]) at hlt_raw
              rw [evalM_subst, evalM_emb] at hlt_raw
              exact (ev_intLt M0 pos u).mp (by
                refine (evalRaw_congr Eq M0.mem intLtFormula ?_ rfl).mp hlt_raw
                funext i; fin_cases i <;> rfl)
          obtain ⟨hno, hstep⟩ := hright u hu hle
          rw [evalM_and, evalM_not, evalM_numMemApp]
          refine ⟨hno, ?_⟩
          rw [evalM_all]; intro u'
          rw [evalM_imp]; intro hsucc_raw
          have hu' : u' = intSuccV M0 u := (ev_integerSucc_iff M0 hu u').mp (by
            change evalM M0.mem _ ε ((Rewriting.emb Constant14.integerSucc.dfn) ⇜ ![#0, #1]) at hsucc_raw
            rw [evalM_subst, evalM_emb] at hsucc_raw
            refine (evalRaw_congr Eq M0.mem Constant14.integerSucc.dfn ?_ rfl).mp hsucc_raw
            funext i; fin_cases i <;> rfl)
          subst hu'
          rw [evalM_bigAnd]; intro item hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨a, _, hitem⟩ := hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨p, _, hitem⟩ := hitem
          rw [List.mem_map] at hitem; obtain ⟨r, hr_filt, rfl⟩ := hitem
          have hedge : cert.edge p a r = true := (List.mem_filter.mp hr_filt).2
          rw [evalM_imp, evalM_and, evalM_appEqNum, evalM_numMemApp, evalM_numMemApp]
          rintro ⟨hgu, hpS⟩
          exact hstep a p r hedge hgu hpS
        · dsimp only [φHead]
          rw [evalM_bigAnd]; intro item hitem
          rw [List.mem_flatMap] at hitem; obtain ⟨qf, _, hitem⟩ := hitem
          rw [List.mem_map] at hitem; obtain ⟨l, _, rfl⟩ := hitem
          rw [evalM_imp, evalM_and, evalM_bvarEqNum, evalM_appEqNum, evalM_numMemApp]
          rintro ⟨hqeq, hLp⟩
          have hqf : q = qf := Fin.ext (vnNatV_inj M0 hqeq)
          subst hqf
          exact hhead l hLp
    rw [hφ_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨q, pos, g, _, _, hpos, hg, _, _, rfl, _, _, _⟩
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt q.isLt),
      (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
  -- Helper: `nodeId cert p < W`
  have hnodeId_lt : ∀ p : Node cert, nodeId cert p < W := by
    intro p
    rcases p with _ | ⟨pq, pl⟩
    · dsimp only [nodeId, W, D]; omega
    · dsimp only [nodeId, W, D]
      have h1 : pq.val + 1 ≤ n := pq.isLt
      have h2 : (pq.val + 1) * cert.dfa.size ≤ n * cert.dfa.size := Nat.mul_le_mul_right _ h1
      have h3 : pq.val * cert.dfa.size + pl.val < pq.val * cert.dfa.size + cert.dfa.size :=
        Nat.add_lt_add_left pl.isLt _
      have h4 : pq.val * cert.dfa.size + cert.dfa.size = (pq.val + 1) * cert.dfa.size := by ring
      omega
  have hnodeId_inj : Function.Injective (nodeId cert) := by
    intro p1 p2 heq
    rcases p1 with _ | ⟨q1, l1⟩ <;> rcases p2 with _ | ⟨q2, l2⟩
    · rfl
    · dsimp only [nodeId] at heq
      have h1 : q2.val * cert.dfa.size + l2.val < n * cert.dfa.size := by
        have hlt := Nat.add_lt_add_left l2.isLt (q2.val * cert.dfa.size)
        have hle : (q2.val + 1) * cert.dfa.size ≤ n * cert.dfa.size := Nat.mul_le_mul_right _ q2.isLt
        have hmul : q2.val * cert.dfa.size + cert.dfa.size = (q2.val + 1) * cert.dfa.size := by ring
        omega
      omega
    · dsimp only [nodeId] at heq
      have h1 : q1.val * cert.dfa.size + l1.val < n * cert.dfa.size := by
        have hlt := Nat.add_lt_add_left l1.isLt (q1.val * cert.dfa.size)
        have hle : (q1.val + 1) * cert.dfa.size ≤ n * cert.dfa.size := Nat.mul_le_mul_right _ q1.isLt
        have hmul : q1.val * cert.dfa.size + cert.dfa.size = (q1.val + 1) * cert.dfa.size := by ring
        omega
      omega
    · dsimp only [nodeId] at heq
      have hdiv : q1.val = q2.val := by
        have h1 := congrArg (· / cert.dfa.size) heq
        rw [Nat.mul_comm q1.val _, Nat.mul_comm q2.val _,
          Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _),
          Nat.div_eq_of_lt l1.isLt, Nat.div_eq_of_lt l2.isLt, add_zero, add_zero] at h1
        exact h1
      have hmod : l1.val = l2.val := by
        have h1 := congrArg (· % cert.dfa.size) heq
        rw [Nat.mul_comm q1.val _, Nat.mul_comm q2.val _,
          Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt l1.isLt, Nat.mod_eq_of_lt l2.isLt] at h1
        exact h1
      rw [Fin.ext hdiv, Fin.ext hmod]
  -- Unpack `checkBlank cert = true`
  simp only [checkBlank, Bool.and_eq_true_iff, Bool.not_eq_true_eq_eq_false] at hb
  obtain ⟨⟨hblank_start, hblank_sink⟩, hblank_closure⟩ := hb
  refine ⟨A, ?_, ?_, ?_⟩
  · -- Initial configuration `simCfgV M0 M 0 ∈ A`
    rw [hA_iff]
    let L0 := constFunV M0 (intSetV M0) (vnNatV M0 D.size) (vnNatV M0 0)
      (vnNatV_lt_mem M0 (Nat.succ_pos _))
    let blankSet := listToV M0 (((nodes cert).filter cert.onBlank).map fun p => vnNatV M0 (nodeId cert p))
    have hblankSet_mem : M0.mem blankSet P_W := by
      rw [mem_powersetV]
      intro w hw
      rw [mem_listToV, List.mem_map] at hw
      obtain ⟨p, _, rfl⟩ := hw
      exact vnNatV_lt_mem M0 (hnodeId_lt p)
    let S0 := constFunV M0 (intSetV M0) P_W blankSet hblankSet_mem
    have hmem_blankSet : ∀ p : Node cert, M0.mem (vnNatV M0 (nodeId cert p)) blankSet ↔ cert.onBlank p = true := by
      intro p
      rw [mem_listToV, List.mem_map]
      constructor
      · rintro ⟨p', hp', heq⟩
        have hp_eq : p' = p := hnodeId_inj (vnNatV_inj M0 heq)
        subst hp_eq
        exact (List.mem_filter.mp hp').2
      · intro hon
        have hp_nodes : p ∈ nodes cert := by rcases p with _ | ⟨pq, pl⟩ <;> simp [nodes]
        exact ⟨p, List.mem_filter.mpr ⟨hp_nodes, hon⟩, rfl⟩
    refine ⟨0, encodeIntV M0 0, emptyTapeV M0, L0, S0,
      encodeIntV_mem M0 0, emptyTapeV_mem_funs M0,
      constFunV_mem_funs M0 _, constFunV_mem_funs M0 _, rfl, ?_, ?_, ?_⟩
    · intro u hu _ a l hgu hLu
      rw [emptyTapeV_app M0 hu] at hgu
      rw [constFunV_app M0 _ hu] at hLu
      have ha : a = 0 := Fin.ext (vnNatV_inj M0 hgu).symm
      have hl : l = 0 := Fin.ext (vnNatV_inj M0 hLu).symm
      subst ha hl
      rw [constFunV_app M0 _ (intSuccV_mem M0 hu), D.blank]
      rfl
    · intro u hu _
      refine ⟨?_, ?_⟩
      · rw [constFunV_app M0 _ hu]
        change ¬ M0.mem (vnNatV M0 (nodeId cert none)) blankSet
        rw [hmem_blankSet none, hblank_sink]
        decide
      · intro a p r hedge hgu hpS
        rw [emptyTapeV_app M0 hu] at hgu
        have ha : a = 0 := Fin.ext (vnNatV_inj M0 hgu).symm
        subst ha
        rw [constFunV_app M0 _ hu, hmem_blankSet] at hpS
        rw [constFunV_app M0 _ (intSuccV_mem M0 hu), hmem_blankSet]
        have ht := allNodes hblank_closure p
        simp only [hpS, if_true] at ht
        have hn := allNodes ht r
        simp [hedge] at hn
        exact hn
    · intro l hL0
      rw [constFunV_app M0 _ (encodeIntV_mem M0 0)] at hL0
      have hl : l = 0 := Fin.ext (vnNatV_inj M0 hL0).symm
      subst hl
      rw [constFunV_app M0 _ (encodeIntV_mem M0 0), hmem_blankSet]
      exact hblank_start
  · -- Closure under `nextStepV M0 M`
    intro y hy
    obtain ⟨q, pos, g, L, S, hpos, hg, hL, hS, rfl, hleft, hright, hhead⟩ := (hA_iff y).mp hy
    obtain ⟨aCode, ha_lt, ha_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    obtain ⟨lCode, hl_lt, hl_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hL hpos)
    let a : Fin 2 := ⟨aCode, ha_lt⟩
    let l : Fin D.size := ⟨lCode, hl_lt⟩
    have hq_in_S : M0.mem (vnNatV M0 (nodeId cert (some (q, l)))) (zfcAppV M0 S pos) := hhead l hl_eq
    have hchk_at := allFin (allFin (allFin hchk q) a) l
    unfold checkAt at hchk_at
    cases hget : tb.get (q, a) with
    | none =>
      rw [hget] at hchk_at
      have hnone_in := (hright pos hpos (Or.inl rfl)).2 a (some (q, l)) none hchk_at ha_eq hq_in_S
      have hnone_out := (hright (intSuccV M0 pos) (intSuccV_mem M0 hpos)
        (Or.inr (intLtV_self_intSuccV M0 hpos))).1
      exact (hnone_out hnone_in).elim
    | some m =>
      rw [hget] at hchk_at
      have hong := hm (q, a) m hget
      have hlu := transLookup_of_ongoing hong
      rw [zfcAppV_nextStepV_cfg M0 M q.val (Nat.lt_succ_of_lt q.isLt) pos g hpos hg a.val a.isLt ha_eq]
      rw [hlu, hA_iff]
      let g' := updateTapeV M0 g pos (vnNatV M0 m.write.val)
      have hg' : M0.mem g' F_g := updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt)
      cases hdir : m.left with
      | false =>
        -- Move right to `pos' = intSuccV M0 pos`
        simp only [Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        let pos' := intSuccV M0 pos
        have hpos' : M0.mem pos' (intSetV M0) := intSuccV_mem M0 hpos
        let lNext : Fin D.size := D.next m.write l
        let L' := updateFunV M0 (intSetV M0) (vnNatV M0 D.size) L pos' (vnNatV M0 lNext.val)
        have hL' : M0.mem L' F_L := updateFunV_mem_funs M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt)
        refine ⟨m.state, pos', g', L', S, hpos', hg', hL', hS, rfl, ?_, ?_, ?_⟩
        · intro u hu hlt a_u l_u hgu hLu
          have hle_pos : intLeV M0 u pos := by
            have h1 := (intLtV_iff_intLeV_intSuccV M0 hu hpos').mp hlt
            rcases h1 with heq | hlt2
            · exact Or.inl (intSuccV_inj M0 hu hpos heq)
            · right
              rcases intLtV_trichotomy M0 hu hpos with h | rfl | hgt
              · exact h
              · exact (intLtV_irrefl M0 _ hlt2).elim
              · have hge := (intLtV_iff_intLeV_intSuccV M0 hpos hu).mp hgt
                rcases hge with heq2 | hlt3
                · rw [← heq2] at hlt
                  exact (intLtV_irrefl M0 _ hlt).elim
                · exact (intLtV_asymm M0 hlt hlt3).elim
          have hu_ne_pos' : u ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hlt)
          rw [updateFunV_app M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt) hu, if_neg hu_ne_pos'] at hLu
          rw [updateFunV_app M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt) (intSuccV_mem M0 hu)]
          rcases hle_pos with rfl | hlt_pos
          · rw [if_pos rfl]
            rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hpos, if_pos rfl] at hgu
            have ha_w : a_u = m.write := Fin.ext (vnNatV_inj M0 hgu).symm
            have hl_w : l_u = l := Fin.ext (vnNatV_inj M0 (hLu.symm.trans hl_eq))
            subst ha_w hl_w; rfl
          · have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
            have hsu_ne_pos' : intSuccV M0 u ≠ pos' := fun h => hu_ne_pos (intSuccV_inj M0 hu hpos h)
            rw [if_neg hsu_ne_pos']
            rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
            exact hleft u hu hlt_pos a_u l_u hgu hLu
        · intro u hu hle_pos'
          have hlt_pos : intLtV M0 pos u := (intLtV_iff_intLeV_intSuccV M0 hpos hu).mpr hle_pos'
          have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
          obtain ⟨hno, hstep⟩ := hright u hu (Or.inr hlt_pos)
          refine ⟨hno, fun a_u p r hedge hgu hpS => ?_⟩
          rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
          exact hstep a_u p r hedge hgu hpS
        · intro l_u hLu
          rw [updateFunV_app M0 hL hpos' (vnNatV_lt_mem M0 lNext.isLt) hpos', if_pos rfl] at hLu
          have hl_eq' : l_u = lNext := Fin.ext (vnNatV_inj M0 hLu).symm
          subst hl_eq'
          simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hchk_at
          exact (hright pos hpos (Or.inl rfl)).2 a (some (q, l)) (some (m.state, lNext)) hchk_at ha_eq hq_in_S
      | true =>
        -- Move left to `pos' = intPredV M0 pos`
        simp only [↓reduceIte]
        let pos' := intPredV M0 pos
        have hpos' : M0.mem pos' (intSetV M0) := intPredV_mem M0 hpos
        have hpos'_lt : intLtV M0 pos' pos := intLtV_intPredV_self M0 hpos
        have hpos_ne_pos' : pos ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hpos'_lt)
        have hsucc_pos' : intSuccV M0 pos' = pos := intSuccV_intPredV M0 hpos
        obtain ⟨a'Code, ha'_lt, ha'_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos')
        let a' : Fin 2 := ⟨a'Code, ha'_lt⟩
        let Sp := listToV M0 (((nodes cert).filter fun s =>
            decide (∀ t : Node cert, cert.edge s m.write t = true →
              M0.mem (vnNatV M0 (nodeId cert t)) (zfcAppV M0 S (intSuccV M0 pos)))).map
            fun s => vnNatV M0 (nodeId cert s))
        have hSp_mem : M0.mem Sp P_W := by
          rw [mem_powersetV]; intro w hw
          rw [mem_listToV, List.mem_map] at hw
          obtain ⟨s, _, rfl⟩ := hw; exact vnNatV_lt_mem M0 (hnodeId_lt s)
        have hmem_Sp : ∀ s : Node cert, M0.mem (vnNatV M0 (nodeId cert s)) Sp ↔
            ∀ t : Node cert, cert.edge s m.write t = true →
              M0.mem (vnNatV M0 (nodeId cert t)) (zfcAppV M0 S (intSuccV M0 pos)) := by
          intro s
          rw [mem_listToV, List.mem_map]
          constructor
          · rintro ⟨s', hs', heq⟩
            have hs_eq : s' = s := hnodeId_inj (vnNatV_inj M0 heq)
            subst hs_eq
            exact of_decide_eq_true (List.mem_filter.mp hs').2
          · intro hall
            have hs_nodes : s ∈ nodes cert := by rcases s with _ | ⟨sq, sl⟩ <;> simp [nodes]
            exact ⟨s, List.mem_filter.mpr ⟨hs_nodes, decide_eq_true hall⟩, rfl⟩
        let Spm := listToV M0 (((nodes cert).filter fun p =>
            decide (∀ s : Node cert, cert.edge p a' s = true →
              M0.mem (vnNatV M0 (nodeId cert s)) Sp)).map
            fun p => vnNatV M0 (nodeId cert p))
        have hSpm_mem : M0.mem Spm P_W := by
          rw [mem_powersetV]; intro w hw
          rw [mem_listToV, List.mem_map] at hw
          obtain ⟨p, _, rfl⟩ := hw; exact vnNatV_lt_mem M0 (hnodeId_lt p)
        have hmem_Spm : ∀ p : Node cert, M0.mem (vnNatV M0 (nodeId cert p)) Spm ↔
            ∀ s : Node cert, cert.edge p a' s = true →
              M0.mem (vnNatV M0 (nodeId cert s)) Sp := by
          intro p
          rw [mem_listToV, List.mem_map]
          constructor
          · rintro ⟨p', hp', heq⟩
            have hp_eq : p' = p := hnodeId_inj (vnNatV_inj M0 heq)
            subst hp_eq
            exact of_decide_eq_true (List.mem_filter.mp hp').2
          · intro hall
            have hp_nodes : p ∈ nodes cert := by rcases p with _ | ⟨pq, pl⟩ <;> simp [nodes]
            exact ⟨p, List.mem_filter.mpr ⟨hp_nodes, decide_eq_true hall⟩, rfl⟩
        let S1 := updateFunV M0 (intSetV M0) P_W S pos Sp
        have hS1 : M0.mem S1 F_S := updateFunV_mem_funs M0 hS hpos hSp_mem
        let S' := updateFunV M0 (intSetV M0) P_W S1 pos' Spm
        have hS' : M0.mem S' F_S := updateFunV_mem_funs M0 hS1 hpos' hSpm_mem
        have hS'_app : ∀ u : M0.V, M0.mem u (intSetV M0) →
            zfcAppV M0 S' u = if u = pos' then Spm else if u = pos then Sp else zfcAppV M0 S u := by
          intro u hu
          rw [updateFunV_app M0 hS1 hpos' hSpm_mem hu]
          by_cases h1 : u = pos'
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1, updateFunV_app M0 hS hpos hSp_mem hu]
        have hnone_not_Sp : ¬ M0.mem (vnNatV M0 (n * D.size)) Sp := by
          change ¬ M0.mem (vnNatV M0 (nodeId cert none)) Sp
          rw [hmem_Sp]
          intro hall
          have h1 := hall none rfl
          exact (hright (intSuccV M0 pos) (intSuccV_mem M0 hpos)
            (Or.inr (intLtV_self_intSuccV M0 hpos))).1 h1
        have hnone_not_Spm : ¬ M0.mem (vnNatV M0 (n * D.size)) Spm := by
          change ¬ M0.mem (vnNatV M0 (nodeId cert none)) Spm
          rw [hmem_Spm]
          intro hall
          exact hnone_not_Sp (hall none rfl)
        refine ⟨m.state, pos', g', L, S', hpos', hg', hL, hS', rfl, ?_, ?_, ?_⟩
        · intro u hu hlt a_u l_u hgu hLu
          have hlt_pos : intLtV M0 u pos := intLtV_trans M0 hu hpos' hpos hlt hpos'_lt
          have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
          rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
          exact hleft u hu hlt_pos a_u l_u hgu hLu
        · intro u hu hle_pos'
          have hsu_mem : M0.mem (intSuccV M0 u) (intSetV M0) := intSuccV_mem M0 hu
          rw [hS'_app u hu, hS'_app (intSuccV M0 u) hsu_mem]
          rcases hle_pos' with rfl | hlt_pos'
          · rw [if_pos rfl, hsucc_pos', if_neg hpos_ne_pos', if_pos rfl]
            refine ⟨hnone_not_Spm, fun a_u p s hedge hgu hpSpm => ?_⟩
            rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hpos',
              if_neg hpos_ne_pos'.symm] at hgu
            have ha_eq' : a_u = a' := Fin.ext (vnNatV_inj M0 (hgu.symm.trans ha'_eq))
            subst ha_eq'
            exact ((hmem_Spm p).mp hpSpm) s hedge
          · have hle_pos : intLeV M0 pos u := by
              have h1 := (intLtV_iff_intLeV_intSuccV M0 hpos' hu).mp hlt_pos'
              rwa [hsucc_pos'] at h1
            have hu_ne_pos' : u ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos')
            rw [if_neg hu_ne_pos']
            rcases hle_pos with rfl | hlt_pos
            · have hsp_ne_pos' : intSuccV M0 pos ≠ pos' := fun h =>
                intLtV_asymm M0 (intLtV_self_intSuccV M0 hpos) (h ▸ hpos'_lt)
              have hsp_ne_pos : intSuccV M0 pos ≠ pos := fun h =>
                intLtV_irrefl M0 _ (h ▸ intLtV_self_intSuccV M0 hpos)
              rw [if_pos rfl, if_neg hsp_ne_pos', if_neg hsp_ne_pos]
              refine ⟨hnone_not_Sp, fun a_u s t hedge hgu hsSp => ?_⟩
              rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hpos, if_pos rfl] at hgu
              have ha_w : a_u = m.write := Fin.ext (vnNatV_inj M0 hgu).symm
              subst ha_w
              exact ((hmem_Sp s).mp hsSp) t hedge
            · have hu_ne_pos : u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hlt_pos)
              have hsu_gt_pos : intLtV M0 pos (intSuccV M0 u) :=
                intLtV_trans M0 hpos hu hsu_mem hlt_pos (intLtV_self_intSuccV M0 hu)
              have hsu_gt_pos' : intLtV M0 pos' (intSuccV M0 u) :=
                intLtV_trans M0 hpos' hpos hsu_mem hpos'_lt hsu_gt_pos
              have hsu_ne_pos' : intSuccV M0 u ≠ pos' := fun h => intLtV_irrefl M0 _ (h ▸ hsu_gt_pos')
              have hsu_ne_pos : intSuccV M0 u ≠ pos := fun h => intLtV_irrefl M0 _ (h ▸ hsu_gt_pos)
              rw [if_neg hu_ne_pos, if_neg hsu_ne_pos', if_neg hsu_ne_pos]
              obtain ⟨hno, hstep⟩ := hright u hu (Or.inr hlt_pos)
              refine ⟨hno, fun a_u p r hedge hgu hpS => ?_⟩
              rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 m.write.isLt) hu, if_neg hu_ne_pos] at hgu
              exact hstep a_u p r hedge hgu hpS
        · intro l' hLl'
          rw [hS'_app pos' hpos', if_pos rfl, hmem_Spm]
          have hstepL := hleft pos' hpos' hpos'_lt a' l' ha'_eq hLl'
          rw [hsucc_pos', hl_eq] at hstepL
          have hnext_eq : cert.dfa.next a' l' = l := Fin.ext (vnNatV_inj M0 hstepL).symm
          intro s hs_edge
          rw [hmem_Sp]
          intro t ht_edge
          simp only [hdir, ↓reduceIte] at hchk_at
          have h1 := allFin (allFin hchk_at l') a'
          simp only [hnext_eq, ↓reduceIte] at h1
          have h2 := allNodes h1 s
          simp only [hs_edge, ↓reduceIte] at h2
          have h3 := allNodes h2 t
          simp only [ht_edge, Bool.not_true, Bool.false_or] at h3
          exact (hright pos hpos (Or.inl rfl)).2 a (some (q, l)) t h3 ha_eq hq_in_S
  · -- Non-halting
    intro y hy heq
    obtain ⟨q, pos, g, _, _, _, _, _, _, rfl, _, _, _⟩ := (hA_iff y).mp hy
    rw [pi1V_kpairV] at heq
    exact Nat.ne_of_lt q.isLt (vnNatV_inj M0 heq)

/- Bridge 3: `reindex` pullback -/

lemma reindex_invariant {n : ℕ} [NeZero n] {M : MachineOf n}
    (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (mirror : Bool)
    (hInv : HasNonHaltingInvariant M0 (reindex M e mirror)) :
    HasNonHaltingInvariant M0 M := by
  obtain ⟨A', hA'0, hA'step, hA'nohalt⟩ := hInv
  let F_g := funsV M0 (intSetV M0) (vnNatV M0 2)
  let φState : SetTheorySemiproposition 7 :=
    bigAnd ((List.finRange n).map fun qf => bvarEqNum 5 qf.val 🡒 bvarEqNum 2 (e qf).val)
  let φPos : SetTheorySemiproposition 7 :=
    if mirror then Rew.subst ![#1, #4] ▹ Rewriting.emb intNegFormula
    else Semiformula.rel Language.Set.Rel.eq ![#1, #4]
  let φTape : SetTheorySemiproposition 7 :=
    if mirror then
      Semiformula.ballMem (&2)
        (∀¹ ((Rew.subst ![#0, #1] ▹ Rewriting.emb intNegFormula) 🡒
          bigAnd ((List.finRange 2).map fun a => appEqNum 2 1 a.val 🡘 appEqNum 5 0 a.val)))
    else Semiformula.rel Language.Set.Rel.eq ![#0, #3]
  let φInA' : SetTheorySemiproposition 7 :=
    ∃¹ ((Rew.subst ![#0, #2, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
        (∃¹ ((Rew.subst ![#0, #4, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
             Semiformula.rel Language.Set.Rel.mem ![#0, &0])))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&1)
      (Semiformula.bexsMem (&2)
        (Semiformula.bexsMem (&3)
          ((∃¹ ((Rew.subst ![#0, #2, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
                (Rew.subst ![#4, #3, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))) ⋏
           Semiformula.bexsMem (&1)
             (Semiformula.bexsMem (&2)
               (Semiformula.bexsMem (&3)
                 (φState ⋏ φPos ⋏ φTape ⋏ φInA'))))))
  let ε : ℕ → M0.V := fun k =>
    if k = 0 then A' else if k = 1 then vnNatV M0 n else if k = 2 then intSetV M0 else F_g
  obtain ⟨A, hA⟩ := sepV M0 (cfgSetV M0 (n + 1)) φ ε
  let mapCfg : Fin n → M0.V → M0.V → M0.V := fun q pos g =>
    kpairV M0 (vnNatV M0 (e q).val)
      (kpairV M0 (if mirror then intNegV M0 pos else pos) (if mirror then flipTapeV M0 g else g))
  have hA_iff : ∀ z : M0.V, M0.mem z A ↔
      ∃ (q : Fin n) (pos g : M0.V),
        M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧
        z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
        M0.mem (mapCfg q pos g) A' := by
    intro z
    rw [hA z]
    have hφ_iff : evalM M0.mem ![z] ε φ ↔
        ∃ (q : Fin n) (pos g : M0.V),
          M0.mem pos (intSetV M0) ∧ M0.mem g F_g ∧
          z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
          M0.mem (mapCfg q pos g) A' := by
      dsimp only [φ]
      rw [evalM_bexsMem]
      constructor
      · rintro ⟨qv, hqv, h⟩
        obtain ⟨qk, hqk, rfl⟩ := (mem_vnNatV_iff M0).mp hqv
        let q : Fin n := ⟨qk, hqk⟩
        rw [evalM_bexsMem] at h; obtain ⟨pos, hpos, h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨g, hg, hpair, h⟩ := h
        have hz_eq := (evalM_kpair3 M0 (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 3 2 1 0).mp hpair
        change evalM M0.mem (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε _ at h
        rw [evalM_bexsMem] at h; obtain ⟨q', hq', h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨pos', hpos', h⟩ := h
        rw [evalM_bexsMem] at h; obtain ⟨g', hg', h⟩ := h
        rw [evalM_and, evalM_and, evalM_and] at h
        rcases h with ⟨hst, hpo, hta, hin⟩
        have hq'_eq : q' = vnNatV M0 (e q).val := by
          dsimp only [φState] at hst
          rw [evalM_bigAnd] at hst
          have hmem : (bvarEqNum (m := 7) 5 q.val 🡒 bvarEqNum 2 (e q).val) ∈
              ((List.finRange n).map fun qf => bvarEqNum (m := 7) 5 qf.val 🡒 bvarEqNum 2 (e qf).val) :=
            List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
          have hitem := hst _ hmem
          rw [evalM_imp, evalM_bvarEqNum, evalM_bvarEqNum] at hitem
          exact hitem rfl
        have hpos'_eq : pos' = if mirror then intNegV M0 pos else pos := by
          cases mirror
          · exact hpo
          · dsimp only [φPos] at hpo
            change evalM M0.mem _ ε ((Rewriting.emb intNegFormula) ⇜ ![#1, #4]) at hpo
            rw [evalM_subst, evalM_emb] at hpo
            exact (ev_intNeg_iff M0 hpos pos').mp (by
              refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mp hpo
              funext i; fin_cases i <;> rfl)
        have hg'_eq : g' = if mirror then flipTapeV M0 g else g := by
          cases mirror
          · exact hta
          · dsimp only [φTape] at hta
            simp only [↓reduceIte] at hta ⊢
            rw [evalM_ballMem] at hta
            refine funsV_ext M0 hg' (flipTapeV_mem_funs M0 hg) fun u hu => ?_
            rw [flipTapeV_app M0 hg hu]
            have hu1 := hta u hu
            rw [evalM_all] at hu1
            have hu2 := hu1 (intNegV M0 u)
            rw [evalM_imp] at hu2
            have hneg' : evalM M0.mem (intNegV M0 u :> u :> g' :> pos' :> q' :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
                ((Rewriting.emb intNegFormula) ⇜ ![#0, #1]) := by
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mpr ((ev_intNeg_iff M0 hu _).mpr rfl)
              funext i; fin_cases i <;> rfl
            have hu3 := hu2 hneg'
            rw [evalM_bigAnd] at hu3
            obtain ⟨ac, hac_lt, hac_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg (intNegV_mem M0 hu))
            let a : Fin 2 := ⟨ac, hac_lt⟩
            have hmem : (appEqNum (m := 9) 2 1 a.val 🡘 appEqNum 5 0 a.val) ∈
                ((List.finRange 2).map fun a => appEqNum (m := 9) 2 1 a.val 🡘 appEqNum 5 0 a.val) :=
              List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
            have hitem := hu3 _ hmem
            rw [evalM_iff, evalM_appEqNum, evalM_appEqNum] at hitem
            rw [hac_eq]
            exact hitem.mpr hac_eq
        have hinA' : M0.mem (kpairV M0 q' (kpairV M0 pos' g')) A' := by
          dsimp only [φInA'] at hin
          rw [evalM_exs] at hin
          rcases hin with ⟨pg', hpg', h2⟩
          change evalM M0.mem (pg' :> g' :> pos' :> q' :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
            ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1]) at hpg'
          rw [evalM_subst, evalM_emb] at hpg'
          have hpg'_eq : pg' = kpairV M0 pos' g' := (ev_kpair M0 pg' pos' g').mp (by
            refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hpg'
            funext i; fin_cases i <;> rfl)
          subst hpg'_eq
          change evalM M0.mem _ ε _ at h2
          rw [evalM_exs] at h2
          rcases h2 with ⟨z', hz', hz'mem⟩
          change evalM M0.mem (z' :> kpairV M0 pos' g' :> g' :> pos' :> q' :> g :> pos :> vnNatV M0 q.val :> z :> ![]) ε
            ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #4, #1]) at hz'
          rw [evalM_subst, evalM_emb] at hz'
          have hz'_eq : z' = kpairV M0 q' (kpairV M0 pos' g') := (ev_kpair M0 z' q' _).mp (by
            refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hz'
            funext i; fin_cases i <;> rfl)
          rwa [hz'_eq] at hz'mem
        subst hq'_eq hpos'_eq hg'_eq
        exact ⟨q, pos, g, hpos, hg, hz_eq, hinA'⟩
      · rintro ⟨q, pos, g, hpos, hg, hz_eq, hinA'⟩
        refine ⟨vnNatV M0 q.val, vnNatV_lt_mem M0 q.isLt, ?_⟩
        rw [evalM_bexsMem]; refine ⟨pos, hpos, ?_⟩
        rw [evalM_bexsMem]; refine ⟨g, hg, ?_, ?_⟩
        · exact (evalM_kpair3 M0 (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε 3 2 1 0).mpr hz_eq
        · let pos' := if mirror then intNegV M0 pos else pos
          let g' := if mirror then flipTapeV M0 g else g
          have hpos' : M0.mem pos' (intSetV M0) := by
            dsimp only [pos']; cases mirror; exact hpos; exact intNegV_mem M0 hpos
          have hg' : M0.mem g' F_g := by
            dsimp only [g']; cases mirror; exact hg; exact flipTapeV_mem_funs M0 hg
          change evalM M0.mem (g :> pos :> vnNatV M0 q.val :> z :> ![]) ε _
          rw [evalM_bexsMem]; refine ⟨vnNatV M0 (e q).val, vnNatV_lt_mem M0 (e q).isLt, ?_⟩
          rw [evalM_bexsMem]; refine ⟨pos', hpos', ?_⟩
          rw [evalM_bexsMem]; refine ⟨g', hg', ?_⟩
          rw [evalM_and, evalM_and, evalM_and]
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [φState]
            rw [evalM_bigAnd]; intro item hitem
            rw [List.mem_map] at hitem; obtain ⟨qf, _, rfl⟩ := hitem
            rw [evalM_imp, evalM_bvarEqNum, evalM_bvarEqNum]
            intro hqeq
            have : q = qf := Fin.ext (vnNatV_inj M0 hqeq)
            subst this; rfl
          · cases mirror
            · rfl
            · dsimp only [φPos, pos']
              change evalM M0.mem _ ε ((Rewriting.emb intNegFormula) ⇜ ![#1, #4])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mpr ((ev_intNeg_iff M0 hpos _).mpr rfl)
              funext i; fin_cases i <;> rfl
          · cases mirror
            · rfl
            · dsimp only [φTape, g']
              simp only [↓reduceIte]
              rw [evalM_ballMem]; intro u hu
              rw [evalM_all]; intro u'
              rw [evalM_imp]; intro hneg_raw
              have hu' : u' = intNegV M0 u := (ev_intNeg_iff M0 hu u').mp (by
                change evalM M0.mem _ ε ((Rewriting.emb intNegFormula) ⇜ ![#0, #1]) at hneg_raw
                rw [evalM_subst, evalM_emb] at hneg_raw
                refine (evalRaw_congr Eq M0.mem intNegFormula ?_ rfl).mp hneg_raw
                funext i; fin_cases i <;> rfl)
              subst hu'
              rw [evalM_bigAnd]; intro item hitem
              rw [List.mem_map] at hitem; obtain ⟨a, _, rfl⟩ := hitem
              rw [evalM_iff, evalM_appEqNum, evalM_appEqNum]
              change zfcAppV M0 (flipTapeV M0 g) u = vnNatV M0 a.val ↔
                zfcAppV M0 g (intNegV M0 u) = vnNatV M0 a.val
              rw [flipTapeV_app M0 hg hu]
          · dsimp only [φInA']
            rw [evalM_exs]
            refine ⟨kpairV M0 pos' g', ?_, ?_⟩
            · change evalM M0.mem _ ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
                ((ev_kpair M0 (kpairV M0 pos' g') pos' g').mpr rfl)
              funext i; fin_cases i <;> rfl
            · change evalM M0.mem _ ε _
              rw [evalM_exs]
              refine ⟨mapCfg q pos g, ?_, hinA'⟩
              change evalM M0.mem _ ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #4, #1])
              rw [evalM_subst, evalM_emb]
              refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr
                ((ev_kpair M0 (mapCfg q pos g) (vnNatV M0 (e q).val) (kpairV M0 pos' g')).mpr rfl)
              funext i; fin_cases i <;> rfl
    rw [hφ_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨q, pos, g, hpos, hg, rfl, _⟩
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt q.isLt),
      (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · -- `simCfgV M0 M 0 ∈ A`
    rw [hA_iff]
    refine ⟨0, encodeIntV M0 0, emptyTapeV M0, encodeIntV_mem M0 0, emptyTapeV_mem_funs M0, rfl, ?_⟩
    have hmap0 : mapCfg 0 (encodeIntV M0 0) (emptyTapeV M0) = simCfgV M0 (reindex M e mirror) 0 := by
      dsimp only [mapCfg, simCfgV, Function.iterate_zero, id_eq, extInit, Constant14.stateCode]
      rw [h0]
      cases mirror
      · rfl
      · rw [intNegV_zero]
        have hfl : flipTapeV M0 (emptyTapeV M0) = emptyTapeV M0 := by
          refine funsV_ext M0 (flipTapeV_mem_funs M0 (emptyTapeV_mem_funs M0)) (emptyTapeV_mem_funs M0) fun u hu => ?_
          rw [flipTapeV_app M0 (emptyTapeV_mem_funs M0) hu, emptyTapeV_app M0 (intNegV_mem M0 hu), emptyTapeV_app M0 hu]
        rw [hfl]
        rfl
    rw [hmap0]
    exact hA'0
  · -- Closure under `nextStepV M0 M`
    intro y hy
    obtain ⟨q, pos, g, hpos, hg, rfl, hinA'⟩ := (hA_iff y).mp hy
    obtain ⟨ac, hac_lt, hac_eq⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    let a : Fin 2 := ⟨ac, hac_lt⟩
    let pos' := if mirror then intNegV M0 pos else pos
    let g' := if mirror then flipTapeV M0 g else g
    have hpos' : M0.mem pos' (intSetV M0) := by
      dsimp only [pos']; cases mirror; exact hpos; exact intNegV_mem M0 hpos
    have hg' : M0.mem g' F_g := by
      dsimp only [g']; cases mirror; exact hg; exact flipTapeV_mem_funs M0 hg
    have ha'_eq : zfcAppV M0 g' pos' = vnNatV M0 a.val := by
      dsimp only [pos', g']
      cases mirror
      · exact hac_eq
      · simp only [↓reduceIte]
        rw [flipTapeV_app M0 hg (intNegV_mem M0 hpos), intNegV_invol M0 hpos]
        exact hac_eq
    have hstepA' := hA'step _ hinA'
    dsimp only [mapCfg] at hstepA'
    rw [zfcAppV_nextStepV_cfg M0 (reindex M e mirror) (e q).val (Nat.lt_succ_of_lt (e q).isLt)
        pos' g' hpos' hg' a.val a.isLt ha'_eq] at hstepA'
    rw [zfcAppV_nextStepV_cfg M0 M q.val (Nat.lt_succ_of_lt q.isLt) pos g hpos hg a.val a.isLt hac_eq]
    have hlu_M : transLookup M q.val a.val = Constant14.transitionCode M q a := by
      dsimp only [transLookup]; rw [dif_pos q.isLt, dif_pos a.isLt]
    have hlu_M' : transLookup (reindex M e mirror) (e q).val a.val =
        Constant14.transitionCode (reindex M e mirror) (e q) a := by
      dsimp only [transLookup]; rw [dif_pos (e q).isLt, dif_pos a.isLt]
    rw [hlu_M]
    rw [hlu_M'] at hstepA'
    cases hMqa : M q a with
    | none =>
      have htc' : Constant14.transitionCode (reindex M e mirror) (e q) a =
          (n, a.val, Constant14.directionCode none) := by
        rw [Constant14.transitionCode, reindex, Equiv.symm_apply_apply, hMqa]; rfl
      rw [htc'] at hstepA'
      exact (hA'nohalt _ hstepA' (pi1V_kpairV M0 _ _)).elim
    | some out =>
      rcases out with ⟨qNext, ⟨sym, d⟩⟩
      have htc : Constant14.transitionCode M q a =
          (Constant14.stateCode qNext, sym.val, Constant14.directionCode (some d)) := by
        rw [Constant14.transitionCode, hMqa]
      have htc' : Constant14.transitionCode (reindex M e mirror) (e q) a =
          (Constant14.stateCode (qNext.map e), sym.val, Constant14.directionCode (some (orient mirror d))) := by
        rw [Constant14.transitionCode, reindex, Equiv.symm_apply_apply, hMqa]; rfl
      rw [htc]
      rw [htc'] at hstepA'
      cases qNext with
      | none =>
        exact (hA'nohalt _ hstepA' (pi1V_kpairV M0 _ _)).elim
      | some qN =>
        rw [hA_iff]
        have hfl_upd : flipTapeV M0 (updateTapeV M0 g pos (vnNatV M0 sym.val)) =
            updateTapeV M0 (flipTapeV M0 g) (intNegV M0 pos) (vnNatV M0 sym.val) := by
          have hg1 := updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt)
          have hg2 := updateTapeV_mem_funs M0 (flipTapeV_mem_funs M0 hg) (intNegV_mem M0 hpos) (vnNatV_lt_mem M0 sym.isLt)
          refine funsV_ext M0 (flipTapeV_mem_funs M0 hg1) hg2 fun u hu => ?_
          rw [flipTapeV_app M0 hg1 hu,
              updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 sym.isLt) (intNegV_mem M0 hu),
              updateTapeV_app M0 (flipTapeV_mem_funs M0 hg) (intNegV_mem M0 hpos) (vnNatV_lt_mem M0 sym.isLt) hu,
              flipTapeV_app M0 hg hu]
          by_cases h1 : u = intNegV M0 pos
          · have h2 : intNegV M0 u = pos := by rw [h1, intNegV_invol M0 hpos]
            rw [if_pos h2, if_pos h1]
          · have h2 : intNegV M0 u ≠ pos := fun h => h1 (by rw [← h, intNegV_invol M0 hu])
            rw [if_neg h2, if_neg h1]
        cases mirror <;> cases d
        · refine ⟨qN, intPredV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intPredV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          simpa [mapCfg, orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
        · refine ⟨qN, intSuccV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intSuccV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          simpa [mapCfg, orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
        · refine ⟨qN, intPredV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intPredV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          dsimp only [mapCfg]
          rw [intNegV_intPredV M0 hpos, hfl_upd]
          simpa [orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
        · refine ⟨qN, intSuccV M0 pos, updateTapeV M0 g pos (vnNatV M0 sym.val),
            intSuccV_mem M0 hpos, updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 sym.isLt), rfl, ?_⟩
          dsimp only [mapCfg]
          rw [intNegV_intSuccV M0 hpos, hfl_upd]
          simpa [orient, Constant14.directionCode, Constant14.stateCode, pos', g'] using hstepA'
  · intro y hy heq
    obtain ⟨q, _, _, _, _, rfl, _⟩ := (hA_iff y).mp hy
    rw [pi1V_kpairV] at heq
    exact Nat.ne_of_lt q.isLt (vnNatV_inj M0 heq)

lemma matches_flip_reindex {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) : Matches (reindex M (Equiv.refl (Fin n)) true) tb.flip := by
  intro k m hk
  rw [get_flip] at hk
  cases hget : tb.get k with
  | none => rw [hget] at hk; simp at hk
  | some m0 =>
    rw [hget, Option.map_some, Option.some.injEq] at hk
    subst hk
    have hong := hm k m0 hget
    have hc := ongoing_command M k m0 hong
    change ongoing (reindex M (Equiv.refl (Fin n)) true) k = some m0.flip
    have hre : reindex M (Equiv.refl (Fin n)) true k.1 k.2 = m0.flip.command := by
      unfold reindex
      rw [Equiv.refl_symm, Equiv.refl_apply, hc]
      rcases m0 with ⟨qm, wm, dm⟩
      cases dm <;> rfl
    unfold ongoing
    rw [hre]
    rcases m0 with ⟨qm, wm, dm⟩
    cases dm <;> rfl

lemma checkCertificate_invariant {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} {val : ℕ}
    (hm : Matches M tb) (hc : checkCertificate tb val = true) :
    HasNonHaltingInvariant M0 M := by
  unfold checkCertificate at hc
  obtain ⟨hb, hchk⟩ := Bool.and_eq_true_iff.mp hc
  cases hmir : (unpack n val).mirror with
  | false =>
    rw [hmir] at hchk
    exact cert_invariant M0 hm hb hchk
  | true =>
    rw [hmir] at hchk
    exact reindex_invariant M0 (Equiv.refl (Fin n)) rfl true
      (cert_invariant M0 (matches_flip_reindex hm) hb hchk)

end Bridges
end C14H2


/-! A finite decision procedure for the 20-state suffix-filter family.
The two actions in its final row are unrestricted. The finite inputs to
the procedure are checked in PairedFamilyEvidence. -/

namespace Constant14.PairedSearch.Family

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory BeaverBound

abbrev M (last : LastRow) := machine (suffixBackend last)
private def ref := M (fun _ => none)

def base : BeaverBound.Program 20 :=
  ((List.finRange 20).flatMap fun q => (List.finRange 2).map fun a => (q,a)).filterMap fun k =>
    (ongoing ref k).map fun m => (k,m)

private theorem from_get (t : BeaverBound.Program 20) (k : Key 20) (m : Move 20)
    (eq : t.get k = some m) : (k,m) ∈ t := by
  induction t with
  | nil => contradiction
  | cons x xs ih =>
    rcases x with ⟨key,mv⟩
    by_cases h : k = key
    · subst key
      simp [BeaverBound.Program.get] at eq
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih (by simpa [BeaverBound.Program.get,h] using eq))

private theorem ref_matches : Matches ref base := by
  intro k m h
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp (from_get base k m h)
  cases he : ongoing ref j with
  | none => simp [he] at hj
  | some v =>
    simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl,rfl⟩ := hj
    exact he

private theorem base_matches (last : LastRow) : Matches (M last) base := by
  rintro ⟨q,a⟩ m h
  have hm := ref_matches (q,a) m h
  by_cases e : q = 19
  · subst q
    fin_cases a <;> contradiction
  · have eq : M last q a = ref q a := by fin_cases q <;> first | rfl | contradiction
    simpa only [ongoing, eq] using hm

def extended (m : Move 20) : BeaverBound.Program 20 := ((19,1),m) :: base

private theorem base_holes : holes base = {(19,0),(19,1)} := by decide +kernel

private theorem first_entry : firstMissing base 660 (start 20) = some (19,1) := by
  set_option maxRecDepth 12000 in decide +kernel

private theorem hole_proof {last : LastRow} {table : BeaverBound.Program 20} {k : Key 20} {n : Nat}
    (hm : Matches (M last) table) (seen : firstMissing table n (start 20) = some k)
    (endRow : ongoing (M last) k = none) : Entailment.Provable 𝗭𝗙𝗖 (halts (M last)) :=
  (DeskHalting.stops_iff_provable _).mp ⟨n+1, firstMissing_stops hm n _ seen endRow⟩

private theorem total_proof {last : LastRow} {a b : Move 20}
    (one : ongoing (M last) (19,1) = some a) (zero : ongoing (M last) (19,0) = some b) :
    Entailment.Provable 𝗭𝗙𝗖 (∼halts (M last)) := by
  have filled := matches_add (matches_add (base_matches last) one) zero
  apply C14Completeness.zfc_complete _
  intro V mem hZFC
  rw [C14Completeness.evalM, C14Completeness.evalRaw_neg]
  let model : C14Stage2.ZFCModel := ⟨V,mem,hZFC⟩
  apply C14H2.not_halts_of_invariant model (M last)
  apply C14H2.no_holes_invariant model filled
  rw [holes_add,holes_add,base_holes]
  decide

structure Group where
  representative : Move 20
  options : List (Move 20)
  cert : Certificate 20

def oriented (mirror : Bool) (m : Move 20) : BeaverBound.Program 20 :=
  if mirror then (extended m).flip else extended m

def Group.check (g : Group) : Bool :=
  checkBlank g.cert && checkMachine (oriented g.cert.mirror g.representative) g.cert &&
    g.options.all (fun m => (List.finRange g.cert.dfa.size).all
      (fun l => checkAt (oriented g.cert.mirror m) g.cert 19 1 l))

private theorem real_id_lt {n : Nat} (c : Certificate n) (q : Fin n) (l : Fin c.dfa.size) :
    q.val*c.dfa.size + l.val < n*c.dfa.size := by
  calc
    _ < q.val*c.dfa.size + c.dfa.size := Nat.add_lt_add_left l.isLt _
    _ = (q.val+1)*c.dfa.size := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ q.isLt

private theorem node_bound {n} (c : Certificate n) (p : Node c) :
    nodeId c p < n*c.dfa.size+1 := by
  rcases p with _ | ⟨q,l⟩
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (real_id_lt c q l)

/-- The targets of all outgoing edges with the same label occupy one
contiguous bit field in the desk's finite-automaton certificate. -/
private def mask {n} (c : Certificate n) (p : Node c) (a : Symbol) : Nat :=
  match p with
  | none => 2^(n*c.dfa.size)
  | some _ => let width := n*c.dfa.size+1
              (c.edges >>> ((2*nodeId c p+a.val)*width)) % 2^width

private theorem mask_bit {n} (c : Certificate n) (p : Node c) (a : Symbol) (t : Node c) :
    (mask c p a).testBit (nodeId c t) = c.edge p a t := by
  cases p with
  | none =>
    rcases t with _ | ⟨q,l⟩
    · exact Nat.testBit_two_pow_self
    · exact Nat.testBit_two_pow_of_ne (Nat.ne_of_gt (real_id_lt c q l))
  | some p =>
    have le : nodeId c t ≤ n*c.dfa.size := Nat.le_of_lt_succ (node_bound c t)
    simp [mask,Certificate.edge,le]

private def included (x y : Nat) := (x &&& y) == x

private theorem included_bit {x y i : Nat} (ok : included x y = true) (hx : x.testBit i = true) :
    y.testBit i = true := by
  have e : x &&& y = x := by simpa [included] using ok
  simpa [Nat.testBit_and,hx] using congrArg (fun v : Nat => v.testBit i) e

private def quickBlank (c : Certificate 20) : Bool :=
  c.onBlank (some (0,0)) && !c.onBlank none &&
    (nodes c).all fun p => if c.onBlank p then included (mask c p 0) c.blankReach else true

private theorem quickBlank_sound {c} (ok : quickBlank c = true) : checkBlank c = true := by
  simp only [quickBlank,checkBlank,Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1,List.all_eq_true.mpr ?_⟩
  intro p hp
  have h := List.all_eq_true.mp ok.2 p hp
  cases e : c.onBlank p with
  | false => simp
  | true =>
    simp only [e,if_true] at h ⊢
    apply List.all_eq_true.mpr
    intro q _
    cases t : c.edge p 0 q with
    | false => simp
    | true => exact included_bit h ((mask_bit c p 0 q).trans t)

private def quickAt (table : BeaverBound.Program 20) (c : Certificate 20) (q : Fin 20)
    (a : Symbol) (l : Fin c.dfa.size) : Bool :=
  let p : Node c := some (q,l)
  match table.get (q,a) with
  | none => c.edge p a none
  | some m =>
    if m.left then
      (List.finRange c.dfa.size).all fun j => (List.finRange 2).all fun b =>
        if c.dfa.next b j = l then (nodes c).all fun s =>
          if c.edge (some (m.state,j)) b s then included (mask c s m.write) (mask c p a)
          else true
        else true
    else c.edge p a (some (m.state,c.dfa.next m.write l))

private theorem quickAt_sound {table c q a l} (ok : quickAt table c q a l = true) :
    checkAt table c q a l = true := by
  cases h : table.get (q,a) with
  | none => simpa [quickAt,checkAt,h] using ok
  | some m =>
    cases d : m.left with
    | false => simpa [quickAt,checkAt,h,d] using ok
    | true =>
      simp only [quickAt,checkAt,h,d,if_true] at ok ⊢
      apply List.all_eq_true.mpr
      intro j hj
      apply List.all_eq_true.mpr
      intro b hb
      have v := List.all_eq_true.mp (List.all_eq_true.mp ok j hj) b hb
      by_cases edge : c.dfa.next b j = l
      · simp only [edge,if_true] at v ⊢
        apply List.all_eq_true.mpr
        intro s hs
        have vr := List.all_eq_true.mp v s hs
        cases prev : c.edge (some (m.state,j)) b s with
        | false => simp [prev]
        | true =>
          simp only [prev,if_true] at vr ⊢
          apply List.all_eq_true.mpr
          intro t _
          cases source : c.edge s m.write t with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_or]
            rw [← mask_bit]
            exact included_bit vr ((mask_bit c s m.write t).trans source)
      · simp [edge]

def Group.quick (g : Group) : Bool :=
  quickBlank g.cert && ((List.finRange 20).all fun q => (List.finRange 2).all fun a =>
    (List.finRange g.cert.dfa.size).all (quickAt (oriented g.cert.mirror g.representative) g.cert q a)) &&
    g.options.all (fun m => (List.finRange g.cert.dfa.size).all
      (quickAt (oriented g.cert.mirror m) g.cert 19 1))

theorem Group.quick_sound {g : Group} (h : g.quick = true) : g.check = true := by
  simp only [Group.quick, Group.check, Bool.and_eq_true] at h ⊢
  refine ⟨⟨quickBlank_sound h.1.1,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro q hq
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro l hl
    exact quickAt_sound (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.2 q hq) a ha) l hl)
  · apply List.all_eq_true.mpr
    intro m hm
    apply List.all_eq_true.mpr
    intro l hl
    exact quickAt_sound (List.all_eq_true.mp (List.all_eq_true.mp h.2 m hm) l hl)

private theorem same_lookup (mirror : Bool) (m v : Move 20) (k : Key 20) (h : k ≠ (19,1)) :
    (oriented mirror m).get k = (oriented mirror v).get k := by
  cases mirror <;> simp [oriented, extended, get_flip, BeaverBound.Program.get,h]

private theorem group_proof (last : LastRow) (m : Move 20) (g : Group)
    (one : ongoing (M last) (19,1) = some m) (mem : m ∈ g.options) (ok : g.check = true) :
    Entailment.Provable 𝗭𝗙𝗖 (∼halts (M last)) := by
  obtain ⟨⟨hb,href⟩,hall⟩ := (show
      (checkBlank g.cert = true ∧ checkMachine (oriented g.cert.mirror g.representative) g.cert = true) ∧
      _ from by simpa only [Group.check, Bool.and_eq_true] using ok)
  have specific := List.all_eq_true.mp hall m mem
  have hc : checkMachine (oriented g.cert.mirror m) g.cert = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro l hl
    by_cases here : (q,a) = ((19,1) : Key 20)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj here
      exact List.all_eq_true.mp specific l hl
    · have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp href q hq) a ha) l hl
      simpa only [checkAt, same_lookup g.cert.mirror m g.representative (q,a) here] using ht
  have hm : Matches (M last) (extended m) := matches_add (base_matches last) one
  apply C14Completeness.zfc_complete _
  intro V membership hZFC
  rw [C14Completeness.evalM, C14Completeness.evalRaw_neg]
  let model : C14Stage2.ZFCModel := ⟨V,membership,hZFC⟩
  apply C14H2.not_halts_of_invariant model (M last)
  cases dir : g.cert.mirror with
  | false => exact C14H2.cert_invariant model hm hb (by simpa [oriented,dir] using hc)
  | true =>
    apply C14H2.reindex_invariant model (Equiv.refl (Fin 20)) rfl true
    exact C14H2.cert_invariant model (C14H2.matches_flip_reindex hm) hb (by simpa [oriented,dir] using hc)

def covered (gs : List Group) : Bool :=
  (moves 20).all fun m => (gs.any fun g => g.options.contains m) ||
    (firstMissing (extended m) 2800 (start 20) == some ((19,0) : Key 20))

def predictsHalt (gs : List Group) (last : LastRow) : Bool :=
  match ongoing (M last) (19,1), ongoing (M last) (19,0) with
  | none, _ => true
  | some _, some _ => false
  | some m, none => !(gs.any fun g => g.options.contains m)

theorem forecast_of_data (gs : List Group) (valid : ∀ g ∈ gs, g.check = true) (all : covered gs = true)
    (last : LastRow) :
    if predictsHalt gs last then Entailment.Provable 𝗭𝗙𝗖 (halts (M last))
    else Entailment.Provable 𝗭𝗙𝗖 (∼halts (M last)) := by
  cases one : ongoing (M last) (19,1) with
  | none => simpa [predictsHalt,one] using hole_proof (base_matches last) first_entry one
  | some m =>
    cases zero : ongoing (M last) (19,0) with
    | some z => simpa [predictsHalt,one,zero] using total_proof one zero
    | none =>
      have found := List.all_eq_true.mp all m (mem_moves m)
      change ((gs.any fun g => g.options.contains m) ||
        (firstMissing (extended m) 2800 (start 20) == some ((19,0) : Key 20))) = true at found
      rw [show predictsHalt gs last = !(gs.any fun g => g.options.contains m) by
        simp only [predictsHalt,one,zero]]
      cases inside : (gs.any fun g => g.options.contains m) with
      | true =>
        obtain ⟨g,hg,member⟩ := List.any_eq_true.mp inside
        exact group_proof last m g one (by simpa using member) (valid g hg)
      | false =>
        rw [inside, Bool.false_or] at found
        exact hole_proof (matches_add (base_matches last) one) (by simpa [extended] using found) zero

def actions : List DirectSearch.Counter.Action :=
  none :: ((none :: (List.finRange 20).map some).flatMap fun q =>
    (List.finRange 2).flatMap fun a => [some (q,⟨a,.left⟩), some (q,⟨a,.right⟩)])

private instance : DecidableEq (Stmt (Fin 2)) := fun a b =>
  decidable_of_iff (a.symbol = b.symbol ∧ a.dir = b.dir)
    ⟨by cases a; cases b; rintro ⟨rfl,rfl⟩; rfl, fun e => e ▸ ⟨rfl,rfl⟩⟩

theorem actions_complete (x : DirectSearch.Counter.Action) : x ∈ actions := by
  rcases x with _ | ⟨q,b,d⟩
  · exact .head _
  · apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨q,?_,List.mem_flatMap.mpr ⟨b, by simp, ?_⟩⟩
    · cases q <;> simp
    · cases d <;> simp

theorem actions_distinct : actions.Nodup ∧ actions.length = 85 := by decide +kernel

def lastTable (z o : DirectSearch.Counter.Action) : LastRow := fun a => if a = 0 then z else o

def tally (gs : List Group) : Nat × Nat :=
  let flags := actions.flatMap fun z => actions.map fun o => predictsHalt gs (lastTable z o)
  (flags.count true, flags.count false)

end Constant14.PairedSearch.Family

namespace Constant14.PairedSearch.Family
open BeaverBound FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
set_option maxRecDepth 30000
set_option maxHeartbeats 64000000
private def g0 : Group := ⟨⟨1,0,true⟩,
  [⟨1,0,true⟩,⟨2,0,true⟩,⟨6,0,true⟩,⟨9,0,true⟩,⟨11,0,true⟩,⟨13,0,true⟩,⟨16,0,true⟩,⟨1,0,false⟩,⟨14,0,false⟩,⟨1,1,true⟩,⟨2,1,true⟩,⟨6,1,true⟩,⟨9,1,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨16,1,true⟩,⟨1,1,false⟩,⟨2,1,false⟩,⟨4,1,false⟩,⟨9,1,false⟩,⟨10,1,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨14,1,false⟩,⟨18,1,false⟩], ⟨true,⟨1,5⟩,0x18666181e400000000020619986079000000000040000000000000400000100000000000001000000100000000004000000000400000000010000000000400000000010000000001000000000040000000001000000000040000000004000000000100000000004000000000004000000010000000000010000000000000040000000001000000000100000000004000004000004040000000000010000000000000000000100000000004000000000400000000010000004001000040000040000000100000000000100000000010000000000400010000040000000001000000018666181e00001000000000100000000004000000000400000000010000000001000040000040000004010000600000400010000040000000001000000100040001000040000000000100004000100000004001000040000040001000100000000000100000000000000104040000000000000000400000000000000000004000000000100000000010000000000400000000020000000002000000000080000000008000000000100000000008000000000400000000020,0x61⟩⟩
private theorem ok0 : g0.check = true := Group.quick_sound (g := g0) (by decide +kernel)
private def g1 : Group := ⟨⟨4,0,true⟩,
  [⟨4,0,true⟩,⟨10,0,true⟩,⟨14,0,true⟩,⟨18,0,true⟩,⟨16,0,false⟩,⟨4,1,true⟩,⟨10,1,true⟩,⟨14,1,true⟩,⟨18,1,true⟩,⟨6,1,false⟩,⟨16,1,false⟩], ⟨true,⟨1,5⟩,0x1918580180400000000006061600601000000000040000000000000400000100000000000001000000100000000004000000000400000000010000000000400000000010000000001000000000040000000001000000000040000000004000000000100000000004000000000004000000010000000000010000000000000040000000001000000000100000000004000004000004440000000000010000001000000000000100000000004000000000400000000010000004441000000000040000000100000000000100000000010000000100400000000040000000001000000191858018000001000000000100000000004000000000400000000010000004001000000000040000044410000000000400000000040000000001000000191858018000040000000000100000000100000004441000000010040000000100000000000100000000000000104440000000000000000401000000000000000004000000000100000000010000000000400000000020000000002000000000080000000008000000000100000000008000000000400000000020,0x1001000061⟩⟩
private theorem ok1 : g1.check = true := Group.quick_sound (g := g1) (by decide +kernel)
private def g2 : Group := ⟨⟨0,0,true⟩,
  [⟨0,0,true⟩,⟨3,0,true⟩,⟨12,0,true⟩,⟨0,0,false⟩,⟨3,0,false⟩,⟨5,0,false⟩,⟨6,0,false⟩,⟨7,0,false⟩,⟨8,0,false⟩,⟨9,0,false⟩,⟨11,0,false⟩,⟨12,0,false⟩,⟨13,0,false⟩,⟨17,0,false⟩,⟨0,1,true⟩,⟨3,1,true⟩,⟨12,1,true⟩,⟨0,1,false⟩,⟨3,1,false⟩,⟨5,1,false⟩,⟨7,1,false⟩,⟨8,1,false⟩,⟨12,1,false⟩], ⟨false,⟨10,6783299081370961870645⟩,0x4000000000060080100000602c010032040040100000200c000000000000000000000000000000000000000000000000000000000000001000000000018020040000180b00400c81001004000008030000000000000000000000000000000000000000000000000000000000000020000000000200c0080000200c018010060000180000000c400000000000000000000000000000000000000000000000000000000000004000000000040480100000404809002024000090000000481000000000000000000000000000000000000000000000000000000000000000400000000004018010000060b80b003a0c0000300000001c0000000000000000000000000000000000000000000000000000000000000400000000004028010000040280500203400005000000028100000000000000000000000000000000000000000000000000000000000001000000000010060040000102620c1081300000c000000060c000000000000000000000000000000000000000000000000000000000000001000000000010420040000184a08400ca1000084000000430000000000000000000000000000000000000000000000000000000000000020000000000200c0080000200c018010060000180000000c40000000000000000000000000000000000000000000000000000000000000010000000000100a0040000180a01400c850000140000000b000000000000000000000000000000000000000000000000000000000000000400000000004018010000060b80b003b0c0000300000001c000000000000000000000000000000000000000000000000000000000000000000000000000000020940200400301000000000004020040000000000000000000000000000004040020024000000000000001000000000000000000000000082500801000c04000000000010080100000000000000000000000000000010100080090000000000000004000000000000000000000000209012004003090000000000001200400000000000000000000000000000001000000000000000000000000000000000000000000000000c2480801000c04000000000008080100000000000000000000000000000000000000040000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000a2440801000e040000000000040801000000000000000000000000000000000000000400000000000000000000000000000000000000000500a004000050000000000000a0040000000000000000000000000000000404002002400000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000020901200400309000000000000120040000000000000000000000000000000100000000000000000000000000000000000000000000000092c09801000c0c000000000000180100000000000000000000000000000010100080090200000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000008002020000012100000000001000800000000000000000000000000000101000800902000000040000040000000000000000000000000020008080000048400000000004002000000000000000000000000000000404002002408000000100000100000000000000000000000000080020a00000125000000000010048000000000000000000000000000001050048009120000000400000400000000000000000000000008000060000000300000000001000800000000000000000000000000000000000800012000000040000000000000000000000000000000082000800000c00000000000000080040000000000000000000000000000010100080090000000002000006000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000008002420000012100000000001020800000000000000000000000000000101020800982000000040000040000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000080020a000001a500000000001004800000000000000000000000000000105004800d920000000400000600000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000082000800000c0400000000000008000000000000000000000000000000001010008009000000000200000400000000000000000000000020800000000308010000000000020110000000000000000000000000000004140020024000000000800001000000000000000000000000082000000000820040000000000080440000000000000000000000000000000400000000000000002000002000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000c2000000000c200400000000000804400000000000000000000000000000105000800900000000020000060000000000000000000000002080020200030100000000000002001000000000000000000000000000000404012002400000000080000100000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000024800000000348010000000000220110000000000000000000000000000004140020024000000008800001000000000000000000000000092008808000c4400000000000008004000000000000000000000000000001010048009000000002200000600000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000001200000000000000080000000000000000000000000000010100080090200000000000006000000000000000000000000208002828003016800000000000200300000000000000000000000000000040401200260800000008000010000000000000000000000000000002400001012000000000008000c000000000000000000000000000001010208009000000002200000400000000000000000000000000000090000040480000000000200030000000000000000000000000000004040820024000000008800001000000000000000000000000000000000000800000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000040680000000000200830000000000000000000000000000004040820034000000008800001800000000000000000000000092000a02000c01a000000000000800c0000000000000000000000000000010100080098200000022000004000000000000000000000000040000a080000068000000000000002000000000000000000000000000000404082003608000000800000180000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000c0000000000000008000000000000000000000000000000001010008009000000000200000600000000000000000000000024800080800300480000000000020030000000000000000000000000000004040020024080000008800001800000000000000000000000092008a02000c05a000000000000800c0000000000000000000000000000010100080098200000022000004000000000000000000000000300000400003000000000000000208000000000000000000000000000000040400200240000000000000010000000000000000000000000c0000100000c00000000000000082000000000000000000000000000000010100080090000000000000004000000000000000000000000208000000003002000000000000200000000000000000000000000000000001000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000020000000000000000000000002080028080030168000000000002002000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000080000000480000000000000020000000000000000000000000000004040020024000000000000001800000000000000000000000082000a02000c0120000000000008008000000000000000000000000000000000000000000000000000000600000000000000000000000020800080000300680000000000020020000000000000000000000000000000100000000000000000000000800000000000000000000000082000202000c01a000000000000800800000000000000000000000000000101000800902000000000000060000000000000000000000002080028080030168000000000002002000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000040000000000000000000000002000000000020000000000000002000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000080000000000c000000000000000800000000000000000000800000000000000000000000000000000000000000000000000000000000002080020000030000000000000002000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000020000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000208000000003000000000000000200000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000020000000000000000000000000000000000000000000000000000000000002080020000030100000000000002000000000000000000000080000000000000000000000000000000000000000000000000000000000000000020000000100000000000000008000000000000000000000000000001010008009000000000000000400000000000000000000000000000080000000400000000000000020000000000000000000000000000004040020024000000000000001000000000000000000000000000000000000000000000000000000400000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000020000000120000000000000008000000000000000000000000000001010008009000000000000000400000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000400000000000000000000000000000000400000000000000000000000000000000000000000000000000000808000004800000000000000200000000000000000000000000000040400200240800000000000010000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000404002002400000000000000100000000000000000000000000000000000000100000000000000000000000000000000000000000000001010008009000000000000000400000000000000000000000000000000000000010000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000404002002400000000000000100000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000010000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010100080090200000000000004000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000002000000010000000000000000800000000000000000000000000000000000000002000000000000000000000000000000000000000000008000000040000000000000002000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000002000000012000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000000000000080800000480000000000000020000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000040400200240000000008000010000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000080000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000001010008009000000000200000400000000000000000000000000100000000000000000000000000010000000000000000000000000000004040020024000000000800001000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000404002002400000000080000100000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000100000000000000000000000000000000000000000000000000000000004040020024000000000800001000000000000000000000000000100000000000000000000000000000000000000000000000000000000010100080090000000002000004000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000040000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000404002002400000000080000100000000000000000000000000000080000000000000000000000004000000000000000000000000000001010008009000000000200000400000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000101000800900000000020000040000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000000000000000000000000000000000000001010008009000000000200000400000000000000000000000000000080000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000001010008009000000000200000400000000000000000000000000000000000200000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000040400200240000000008000010000000000000000000000000000000000000040000000000000000400000000000000000000000000000101000800900000000020000040000000000000000000000000000000000008000000000000000001000000000000000000000000000000404002002408000000080000100000000000000000000000000000000000010000000000000000004000000000000000000000000000001010008009000000000200000400000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000020000000000000000040000000000000000000000000000010100080090000000002000004000000000000000000000000000000000000020000000000000000100000000000000000000000000000040400200240800000008000010000000000000000000000000000000000000040000000000000000000000000000000000000000000000101000800900000000020000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000800000000008000000000000000800000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000020000000000300000000000000020000000000000000000000000000000000000000000004000000000000000000000000000000000000082000800000c040000000000000800000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000082000000000c0000000000000008000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000082000800000c040000000000000800000000000000000000000000000000000000000000004000000000000000000000000000000000000000008000000040000000000000002000000000000000000000000000000404002002400000000000000100000000000000000000000000000020000000100000000000000008000000000000000000000000000001010008009000000000000000400000000000000000000000000000002000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000008000000048000000000000002000000000000000000000000000000404002002400000000000000100000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000202000001200000000000000080000000000000000000000000000010100080090200000000000004000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000100000000800000000000000040000000000000000000000000000000000000000000000000000002000000000000000000000000000000400000002000000000000000100000000000000000000000000000000000000000000000000000040000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000900000000000000040000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000004040000024000000000000001000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000,0x4040020024080000000800001⟩⟩
private theorem ok2 : g2.check = true := Group.quick_sound (g := g2) (by decide +kernel)
private def g3 : Group := ⟨⟨5,0,true⟩,
  [⟨5,0,true⟩,⟨7,0,true⟩,⟨8,0,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨8,1,true⟩], ⟨true,⟨14,12315418956215072649702573824846956⟩,0x20204040000101000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080210000008400000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202040400001010000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808101000004040000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102020400000810000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020804100000104000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004200840000021000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808101000004040000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100820100000804000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028005000000140000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000c000000300000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800900000024000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000880110000004400000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180030000000c000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180030000000c0000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000001080000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000004c0000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000002120000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000000000000000108000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000108800000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000001000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000400000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000004000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000001000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000400000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000040000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000c00130000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000c00120000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000020204040000101000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000e00138000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000038004c00000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000c0013000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000004000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000010000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000001000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000420000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000001080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000001090000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000042000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000084400000000000000000000000000000000000000000000000000000000000000000000000000080000000,0x800080000001⟩⟩
private theorem ok3 : g3.check = true := Group.quick_sound (g := g3) (by decide +kernel)
private theorem covered_all : covered [g0,g1,g2,g3] = true := by decide +kernel
def classification (last : LastRow) := predictsHalt [g0,g1,g2,g3] last
theorem classification_correct (last : LastRow) :
    if classification last then Entailment.Provable 𝗭𝗙𝗖 (halts (M last))
    else Entailment.Provable 𝗭𝗙𝗖 (∼halts (M last)) := by
  apply forecast_of_data [g0,g1,g2,g3] (all := covered_all)
  intro g mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
theorem classification_count :
    let flags := actions.flatMap fun z => actions.map fun o => classification (lastTable z o)
    (flags.count true, flags.count false) = (500, 6725) := by
  change tally [g0,g1,g2,g3] = (500,6725)
  decide +kernel
theorem all_completions_decided (last : LastRow) :
    Entailment.Provable 𝗭𝗙𝗖 (halts (M last)) ∨ Entailment.Provable 𝗭𝗙𝗖 (∼halts (M last)) := by
  have h := classification_correct last
  cases e : classification last with
  | false => exact .inr (by simpa [e] using h)
  | true => exact .inl (by simpa [e] using h)
theorem no_independent_completion (last : LastRow) :
    ¬ (𝗭𝗙𝗖 ⊬ halts (M last) ∧ 𝗭𝗙𝗖 ⊬ ∼halts (M last)) := by
  intro h
  exact (all_completions_decided last).elim h.1 h.2
#print axioms all_completions_decided
#print axioms classification_count
#print axioms no_independent_completion
end Constant14.PairedSearch.Family