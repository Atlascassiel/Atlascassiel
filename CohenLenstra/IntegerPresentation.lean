import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-!
# Integer generators and relations for a product of cyclic groups

Coordinatewise reduction of integer vectors modulo n_i has kernel the
integer vectors with ith coordinate divisible by n_i. A homomorphism
from the free integer generators lifts through any surjection. If every
n_i is divisible by p, maps into a group killed by p vanish on the relations.
-/

namespace Syxtek.CohenLenstra.IntegerPresentation

open scoped BigOperators

variable {ι : Type*}

def residues (n : ι → ℕ) : (ι → ℤ) →+ ((i : ι) → ZMod (n i)) where
  toFun x i := (x i : ZMod (n i))
  map_zero' := by ext i; exact Int.cast_zero
  map_add' x y := by ext i; exact Int.cast_add _ _

def relations (n : ι → ℕ) : (ι → ℤ) →+ (ι → ℤ) where
  toFun x i := (n i : ℤ) * x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem residues_surjective (n : ι → ℕ) : Function.Surjective (residues n) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x,funext hx⟩

theorem relations_injective (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) :
    Function.Injective (relations n) := by
  intro x y h
  funext i
  have hi : (n i : ℤ) * x i = n i * y i := congrFun h i
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (hn i)) hi

theorem range_relations (n : ι → ℕ) : (relations n).range = (residues n).ker := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    apply funext
    intro i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨z i,rfl⟩
  · intro hx
    have hc (i : ι) : (n i : ℤ) ∣ x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (show residues n x = 0 from hx) i)
    choose z hz using hc
    exact ⟨z, funext fun i => (hz i).symm⟩

theorem kill_relations {E : Type*} [AddCommGroup E] (p : ℕ)
    (killed : ∀ e : E, (p : ℤ) • e = 0) (n : ι → ℕ) (hn : ∀ i, p ∣ n i)
    (d : (ι → ℤ) →+ E) : d.comp (relations n) = 0 := by
  choose m hm using hn
  ext x
  let y : ι → ℤ := fun i => (m i : ℤ)*x i
  have hy : relations n x = (p : ℤ) • y := by
    funext i
    change (n i : ℤ) * x i = (p : ℤ) * ((m i : ℤ) * x i)
    rw [hm, Nat.cast_mul,mul_assoc]
  change d (relations n x) = 0
  rw [hy,map_zsmul,killed]

/-- Choose lifts for each coordinate generator and extend by integer
linearity. No splitting of the map q on its whole target is required. -/
theorem lift_free_generators [Fintype ι] {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (q : H →+ G) (hq : Function.Surjective q) (f : (ι → ℤ) →+ G) :
    ∃ F : (ι → ℤ) →+ H, ∀ x, q (F x) = f x := by
  classical
  let basis (i : ι) : ι → ℤ := Pi.single i 1
  choose a ha using fun i => hq (f (basis i))
  let F : (ι → ℤ) →+ H :=
    { toFun := fun x => ∑ i, x i • a i
      map_zero' := by simp
      map_add' := fun x y => by simp [add_zsmul,Finset.sum_add_distrib] }
  have expand (x : ι → ℤ) : (∑ i, x i • basis i) = x := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [basis,Pi.smul_apply]
    · intro i _ hij
      simp [basis,Pi.smul_apply,hij.symm]
    · simp
  refine ⟨F, fun x => ?_⟩
  change q (∑ i, x i • a i) = f x
  calc
    _ = ∑ i, x i • f (basis i) := by simp [map_sum,map_zsmul,ha]
    _ = f (∑ i, x i • basis i) := by simp only [map_sum,map_zsmul]
    _ = f x := congrArg f (expand x)

end Syxtek.CohenLenstra.IntegerPresentation
