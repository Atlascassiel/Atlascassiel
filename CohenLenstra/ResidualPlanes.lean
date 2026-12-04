module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum

public section

namespace Syxtek.CohenLenstra.ResidualPlanes

/-- Over the field with three elements, two vectors span four possible nonzero lines. -/
theorem span_pair_directions {M : Type*} [AddCommGroup M] [Module (ZMod 3) M] (x y z : M) :
    z ∈ Submodule.span (ZMod 3) ({x,y} : Set M) ↔
      z ∈ ({0,x,-x,y,-y,x+y,-(x+y),x-y,-(x-y)} : Set M) := by
  have scalars : ∀ c : ZMod 3, c=0 ∨ c=1 ∨ c=(-1) := by decide
  constructor
  · intro hz
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
    rcases scalars a with ha|ha|ha <;> rcases scalars b with hb|hb|hb <;>
      simp [ha,hb,sub_eq_add_neg,add_comm]
  · intro hz
    let V := Submodule.span (ZMod 3) ({x,y} : Set M)
    have hx : x ∈ V := Submodule.subset_span (by simp)
    have hy : y ∈ V := Submodule.subset_span (by simp)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact V.zero_mem
    · exact hx
    · exact V.neg_mem hx
    · exact hy
    · exact V.neg_mem hy
    · exact V.add_mem hx hy
    · exact V.neg_mem (V.add_mem hx hy)
    · exact V.sub_mem hx hy
    · exact V.neg_mem (V.sub_mem hx hy)

/-- Discarding every plane that contains a bad pair costs at most one plane per bad pair. -/
theorem discard_plane_bound {ι : Type*} (planes : Finset ι) (badPairs : ι → ℕ) :
    48*planes.card ≤ 48*(planes.filter (fun v => badPairs v=0)).card +
      48*∑ v ∈ planes, badPairs v := by
  have each (v : ι) : 1 ≤ (if badPairs v=0 then 1 else 0)+badPairs v := by
    by_cases h : badPairs v=0
    · simp [h]
    · simp [h]
      omega
  have total := Finset.sum_le_sum (s := planes) (fun v _ => each v)
  have h : planes.card ≤ (planes.filter (fun v => badPairs v=0)).card + ∑ v ∈ planes, badPairs v := by
    simpa [Finset.sum_add_distrib] using total
  simpa [Nat.mul_add] using Nat.mul_le_mul_left 48 h

/-- Three-spaces through a two-plane correspond to the projective points of its quotient. -/
theorem quotient_plane_incidence {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    (P : Submodule (ZMod 3) V) (nine : Nat.card P=9) :
    18*Nat.card (Projectivization (ZMod 3) (V ⧸ P))=Nat.card V-9 := by
  have whole : Nat.card V=Nat.card (V ⧸ P)*Nat.card P :=
    P.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
  rw [nine] at whole
  let : Finite (V ⧸ P) := Finite.of_surjective P.mkQ P.mkQ_surjective
  have quotient := Projectivization.card' (ZMod 3) (V ⧸ P)
  have field : Nat.card (ZMod 3)=3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [field] at quotient
  omega

/-- Each three-space contributes 18 vectors outside a fixed two-plane and 11,232 ordered bases. -/
theorem incidence_weight {spaces torsion : ℕ} (incidence : 18*spaces=torsion-9) :
    11232*spaces=624*(torsion-9) := by omega

/-- Sum the rank-three loss when each bad pair can occur in several three-spaces. -/
theorem triple_loss_bound {ι : Type*} (sample : Finset ι) (bad triples torsion : ι → ℕ)
    (cap : ℕ) (bounded : ∀ d ∈ sample, torsion d ≤ cap)
    (pointwise : ∀ d ∈ sample, triples d ≤ 624*(torsion d-9)*bad d) :
    ∑ d ∈ sample, triples d ≤ 624*cap*∑ d ∈ sample, bad d := by
  calc
    _ ≤ ∑ d ∈ sample, 624*cap*bad d := Finset.sum_le_sum fun d hd =>
      (pointwise d hd).trans (Nat.mul_le_mul_right (bad d)
        (Nat.mul_le_mul_left 624 ((Nat.sub_le (torsion d) 9).trans (bounded d hd))))
    _ = _ := (Finset.mul_sum ..).symm

/-- With product cutoff X^(27/40), the normalized leading error decays by a fixed power. -/
theorem short_pair_rate {X : ℝ} (h : 0<X) :
    X^(1597/5000 : ℝ)*(X^(27/40 : ℝ))^(3/2 : ℝ)/X^(1/3 : ℝ)/X =
      X^(-(43/30000 : ℝ)) := by
  rw [← Real.rpow_mul h.le, ← Real.rpow_add h, ← Real.rpow_sub h]
  conv_lhs =>
    rhs
    rw [← Real.rpow_one X]
  rw [← Real.rpow_sub h]
  norm_num

end Syxtek.CohenLenstra.ResidualPlanes

#print axioms Syxtek.CohenLenstra.ResidualPlanes.span_pair_directions
#print axioms Syxtek.CohenLenstra.ResidualPlanes.discard_plane_bound
#print axioms Syxtek.CohenLenstra.ResidualPlanes.incidence_weight
#print axioms Syxtek.CohenLenstra.ResidualPlanes.triple_loss_bound
#print axioms Syxtek.CohenLenstra.ResidualPlanes.short_pair_rate

#print axioms Syxtek.CohenLenstra.ResidualPlanes.quotient_plane_incidence
