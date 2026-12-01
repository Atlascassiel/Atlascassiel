import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Dimension.Free

/-! Count quotient maps out of finite-index quotients by first choosing the
map on the ambient abelian group. The equivalences also apply to infinite
ambient groups such as a free integer lattice. -/

namespace Syxtek.CohenLenstra.IndexedLatticeFlags

open scoped BigOperators

abbrev Epi (A B : Type*) [Group A] [Group B] := {f : A →* B // Function.Surjective f}

abbrev AtIndex (F : Type*) [Group F] (d : ℕ) := {L : Subgroup F // L.index = d}

/-- A quotient epimorphism is the same as an epimorphism killing the subgroup. -/
def descend {F B : Type*} [CommGroup F] [Group B] (L : Subgroup F) :
    Epi (F ⧸ L) B ≃ {f : Epi F B // L ≤ f.val.ker} where
  toFun f := ⟨⟨f.val.comp (QuotientGroup.mk' L),
    f.property.comp (QuotientGroup.mk'_surjective L)⟩, by
      intro x hx
      change f.val (x : F ⧸ L) = 1
      rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]⟩
  invFun f := ⟨QuotientGroup.lift L f.val.val f.property, by
    intro b
    obtain ⟨x,hx⟩ := f.val.property b
    exact ⟨(x : F ⧸ L), hx⟩⟩
  left_inv f := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L y
    rfl
  right_inv _ := rfl

/-- A subgroup of ambient index d times the kernel index, contained in that
kernel, is a subgroup of relative index d in the kernel. -/
def kernel_subgroups {F B : Type*} [CommGroup F] [Group B] [Finite B]
    (f : Epi F B) (d : ℕ) :
    {L : Subgroup F // L.index = d * Nat.card B ∧ L ≤ f.val.ker} ≃ AtIndex f.val.ker d := by
  have idx : f.val.ker.index = Nat.card B :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f.val f.property).toEquiv
  refine
    { toFun := fun L => ⟨L.val.subgroupOf f.val.ker, ?_⟩
      invFun := fun K => ⟨K.val.map f.val.ker.subtype, ?_, Subgroup.map_subtype_le _⟩
      left_inv := fun L => Subtype.ext (Subgroup.map_subgroupOf_eq_of_le L.property.2)
      right_inv := fun K => Subtype.ext (Subgroup.comap_map_eq_self_of_injective
        f.val.ker.subtype_injective K.val) }
  · have mul := Subgroup.relIndex_mul_index L.property.2
    rw [idx, L.property.1] at mul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos mul
  · rw [Subgroup.index_map_subtype, K.property, idx]

/-- Count flags in either order. Choose the smaller sublattice first, or
choose an epimorphism onto B and then a subgroup of its kernel. -/
def indexed_flags (F B : Type*) [CommGroup F] [Group B] [Finite B] (d : ℕ) :
    (Σ L : AtIndex F (d * Nat.card B), Epi (F ⧸ L.val) B) ≃
      (Σ f : Epi F B, AtIndex f.val.ker d) := by
  let swap : (Σ L : AtIndex F (d * Nat.card B), {f : Epi F B // L.val ≤ f.val.ker}) ≃
      (Σ f : Epi F B, {L : Subgroup F // L.index = d * Nat.card B ∧ L ≤ f.val.ker}) :=
    { toFun := fun ⟨L,f⟩ => ⟨f.val, L.val, L.property, f.property⟩
      invFun := fun ⟨f,L⟩ => ⟨⟨L.val,L.property.1⟩, f,L.property.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let first := Equiv.sigmaCongrRight (fun L : AtIndex F (d * Nat.card B) =>
    descend (B := B) L.val)
  let last := Equiv.sigmaCongrRight (fun f : Epi F B => kernel_subgroups f d)
  exact first.trans (swap.trans last)

/-- Isomorphic groups have equivalent sets of subgroups of each given index. -/
def transport_index {F K : Type*} [Group F] [Group K] (e : F ≃* K) (d : ℕ) :
    AtIndex F d ≃ AtIndex K d :=
  Equiv.subtypeEquiv e.mapSubgroup.toEquiv fun L => by
    change L.index = d ↔ (L.map e.toMonoidHom).index = d
    rw [show (L.map e.toMonoidHom).index = L.index from L.index_map_equiv e]

/-- When the epimorphism kernels are isomorphic to the ambient group,
the flag count is a product of two independent finite cardinalities. -/
theorem count_flags (F B : Type*) [CommGroup F] [Group B] [Finite B] (d : ℕ)
    (kernels : ∀ f : Epi F B, Nonempty (f.val.ker ≃* F)) :
    Nat.card (Σ L : AtIndex F (d * Nat.card B), Epi (F ⧸ L.val) B) =
      Nat.card (Epi F B) * Nat.card (AtIndex F d) := by
  classical
  let eq := (indexed_flags F B d).trans
    ((Equiv.sigmaCongrRight fun f : Epi F B => transport_index (kernels f).some d).trans
      (Equiv.sigmaEquivProd _ _))
  exact (Nat.card_congr eq).trans (Nat.card_prod _ _)

/-- Every surjection from a free integer lattice to a finite abelian group
has a kernel isomorphic to the lattice itself, also in dimension zero. -/
theorem free_lattice_kernel (n : ℕ) (B : Type*) [CommGroup B] [Finite B]
    (f : Epi (Multiplicative (Fin n → ℤ)) B) :
    Nonempty (f.val.ker ≃* Multiplicative (Fin n → ℤ)) := by
  let V := Fin n → ℤ
  let : Finite (Additive B) := (inferInstance : Finite B)
  let g : V →+ Additive B := f.val.toAdditive
  let N : Submodule ℤ V := g.ker.toIntSubmodule
  have qfinite : Finite (V ⧸ N) := by
    change Finite (V ⧸ g.ker)
    exact Finite.of_injective _ (QuotientAddGroup.quotientKerEquivOfSurjective g f.property).injective
  have full := (Submodule.finiteQuotient_iff N).mp qfinite
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq full
  let same : f.val.ker ≃* Multiplicative N :=
    { toFun := fun x => Multiplicative.ofAdd ⟨x.val.toAdd, x.property⟩
      invFun := fun x => ⟨Multiplicative.ofAdd x.toAdd.val, x.toAdd.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl }
  exact ⟨same.trans e.toAddEquiv.toMultiplicative⟩

/-- The integer-lattice double count at every relative index and finite target. -/
theorem integer_lattice_flags (n d : ℕ) (B : Type*) [CommGroup B] [Finite B] :
    Nat.card (Σ L : AtIndex (Multiplicative (Fin n → ℤ)) (d * Nat.card B),
      Epi (Multiplicative (Fin n → ℤ) ⧸ L.val) B) =
      Nat.card (Epi (Multiplicative (Fin n → ℤ)) B) *
        Nat.card (AtIndex (Multiplicative (Fin n → ℤ)) d) :=
  count_flags _ B d (free_lattice_kernel n B)

end Syxtek.CohenLenstra.IndexedLatticeFlags
