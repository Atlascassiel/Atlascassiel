import CohenLenstra.ElementaryQuotients

/-!
# Automorphisms of an abelian extension that fix its endpoints

For a surjection q from H to G, translating a lift of g by a homomorphism
from G into ker q gives every automorphism of H inducing the identity on
the kernel and the quotient. This is the denominator in the conversion
from marked kernel counts to ordinary quotient counts.
-/

namespace Syxtek.CohenLenstra

variable {H G : Type*} [CommGroup H] [CommGroup G]

private abbrev FixedEnds (q : H →* G) :=
  {e : H ≃* H // (∀ x, q (e x) = q x) ∧ (∀ x : q.ker, e x = (x : H))}

private def shear (q : H →* G) (h : G →* q.ker) : H ≃* H where
  toFun x := x * (h (q x) : H)
  invFun x := x * (h (q x) : H)⁻¹
  left_inv x := by
    simp only [map_mul, show q (h (q x) : H) = 1 from (h (q x)).property, mul_one]
    group
  right_inv x := by
    simp only [map_mul, map_inv, show q (h (q x) : H) = 1 from (h (q x)).property,
      inv_one, mul_one]
    group
  map_mul' x y := by simp [mul_mul_mul_comm]

private def difference (q : H →* G) (e : FixedEnds q) : H →* q.ker where
  toFun x := ⟨x⁻¹*e.val x, by
    change q (x⁻¹*e.val x) = 1
    rw [map_mul, map_inv, e.property.1, inv_mul_cancel]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change (x*y)⁻¹ * e.val (x*y) = (x⁻¹ * e.val x) * (y⁻¹ * e.val y)
    rw [mul_inv_rev, map_mul]
    ac_rfl

private lemma kills_kernel (q : H →* G) (e : FixedEnds q) : q.ker ≤ (difference q e).ker := by
  intro x hx
  change difference q e x = 1
  apply Subtype.ext
  change x⁻¹*e.val x = 1
  rw [e.property.2 ⟨x,hx⟩, inv_mul_cancel]

/-- The equivalence fixes the identification of both ends of the extension. -/
noncomputable def homEquivExtensionAut (q : H →* G) (hq : Function.Surjective q) :
    (G →* q.ker) ≃ FixedEnds q := by
  let descent := homEquivKillingKernel (C := q.ker) q hq
  let make (h : G →* q.ker) : FixedEnds q :=
    ⟨shear q h, fun x => by
      change q (x*(h (q x) : H)) = q x
      rw [map_mul, show q (h (q x) : H) = 1 from (h (q x)).property, mul_one],
     fun x => by
      change (x : H)*(h (q x) : H) = x
      rw [show q (x : H) = 1 from x.property, map_one, Subgroup.coe_one, mul_one]⟩
  let diff (e : FixedEnds q) := (⟨difference q e, kills_kernel q e⟩ :
    {g : H →* q.ker // q.ker ≤ g.ker})
  refine ⟨make, fun e => descent.symm (diff e), ?_, ?_⟩
  · intro h
    apply descent.injective
    rw [descent.apply_symm_apply]
    apply Subtype.ext
    ext x
    change x⁻¹*(x*(h (q x) : H)) = h (q x)
    group
  · intro e
    let h := descent.symm (diff e)
    have hh : descent h = diff e := descent.apply_symm_apply (diff e)
    apply Subtype.ext
    ext x
    have hx := congrArg (fun g : {g : H →* q.ker // q.ker ≤ g.ker} => ((g.val x : q.ker) : H)) hh
    change (h (q x) : H) = x⁻¹*e.val x at hx
    change x*(h (q x) : H) = e.val x
    rw [hx]
    group

theorem card_extension_aut (q : H →* G) (hq : Function.Surjective q) :
    Nat.card {e : H ≃* H // (∀ x, q (e x) = q x) ∧ (∀ x : q.ker, e x = (x : H))} =
      Nat.card (G →* q.ker) := (Nat.card_congr (homEquivExtensionAut q hq)).symm

end Syxtek.CohenLenstra
