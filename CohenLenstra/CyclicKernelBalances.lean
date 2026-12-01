import Mathlib

/-! A cyclic quotient of order equal to the ambient exponent splits.
This gives the vanishing within each diagonal block of the marked-kernel
matrix. A second lemma locates a positive signed deficit in a finite sample.
Syxtek (@Atlascassiel), with Codex. -/

namespace Syxtek.CohenLenstra.CyclicKernelBalances

variable {A : Type*} [AddCommGroup A] {n : ℕ}

/-- A lift of the cyclic generator killed by the quotient order gives a section. -/
theorem cyclic_section (f : A →+ ZMod n) (x : A) (generator : f x = 1)
    (killed : n • x = 0) :
    ∃ s : ZMod n →+ A, Function.RightInverse s f := by
  let g : {h : ℤ →+ A // h (n : ℤ) = 0} :=
    ⟨zmultiplesHom A x, by simpa using killed⟩
  refine ⟨ZMod.lift n g, ?_⟩
  intro y
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective y
  rw [ZMod.lift_coe]
  change f (i • x) = (i : ZMod n)
  simp [generator]

/-- A surjection onto a cyclic group whose order kills the source splits. -/
theorem splits_at_exponent (f : A →+ ZMod n) (onto : Function.Surjective f)
    (killed : ∀ a : A, n • a = 0) : Nonempty (A ≃+ f.ker × ZMod n) := by
  obtain ⟨x, hx⟩ := onto 1
  obtain ⟨s, section_eq⟩ := cyclic_section f x hx (killed x)
  let liftKernel (a : A) : f.ker :=
    ⟨a-s (f a), by change f (a-s (f a)) = 0; simp [section_eq (f a)]⟩
  refine ⟨{
    toFun := fun a => (liftKernel a, f a)
    invFun := fun b => b.1.val + s b.2
    left_inv := fun a => sub_add_cancel _ _
    right_inv := ?_
    map_add' := ?_ }⟩
  · rintro ⟨b,y⟩
    have eq : f ((b : A)+s y) = y := by
      rw [map_add, show f (b : A) = 0 from b.property, section_eq y, zero_add]
    refine Prod.ext (Subtype.ext ?_) eq
    change (b : A) + s y - s (f ((b : A)+s y)) = b
    rw [eq, add_sub_cancel_right]
  · intro a b
    refine Prod.ext (Subtype.ext ?_) (f.map_add a b)
    change a+b-s (f (a+b)) = (a-s (f a))+(b-s (f b))
    rw [map_add, map_add]
    abel

/-- Labelled surjections in one marked cyclic row. -/
noncomputable def marked (A : Type*) [AddCommGroup A] (n : ℕ) (B : Type*)
    [AddCommGroup B] : ℕ :=
  Nat.card {f : A →+ ZMod n // Function.Surjective f ∧ Nonempty (f.ker ≃+ B)}

/-- Within an exponent block, only the type obtained by adjoining the cyclic
factor to the prescribed kernel can contribute. -/
theorem marked_eq_zero (B : Type*) [AddCommGroup B] (killed : ∀ a : A, n • a = 0)
    (different : ¬ Nonempty (A ≃+ B × ZMod n)) : marked A n B = 0 := by
  let : IsEmpty {f : A →+ ZMod n // Function.Surjective f ∧ Nonempty (f.ker ≃+ B)} :=
    ⟨by
      rintro ⟨f, onto, ⟨kernel⟩⟩
      obtain ⟨split⟩ := splits_at_exponent f onto killed
      exact different ⟨split.trans (kernel.prodCongr (AddEquiv.refl _))⟩⟩
  exact Nat.card_of_isEmpty

/-- A positive net count deficit forces an individual residual type's deficit
to be at least the total divided by the number of types considered. -/
theorem exists_type_deficit {ι : Type*} [Fintype ι] [Nonempty ι]
    (ordinary markedCount : ι → ℝ) :
    ∃ b : ι, (∑ i : ι, (ordinary i - markedCount i)) ≤
      (Fintype.card ι : ℝ) * (ordinary b - markedCount b) := by
  classical
  obtain ⟨b, _, large⟩ := Finset.exists_max_image Finset.univ
    (fun i => ordinary i - markedCount i) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  calc
    (∑ i : ι, (ordinary i - markedCount i)) ≤ ∑ _i : ι, (ordinary b - markedCount b) :=
      Finset.sum_le_sum fun i hi => large i hi
    _ = _ := by simp [nsmul_eq_mul, mul_sub]

end Syxtek.CohenLenstra.CyclicKernelBalances
