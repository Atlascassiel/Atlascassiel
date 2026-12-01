import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2
import Mathlib

/-! # A uniform bound for a finite-group quotient on high-rank sources

I combine finite abelian duality and the classification of finite abelian
groups with a polynomial estimate to prove the rank-slice domination step.
The character count and cyclic decomposition are from my earlier files.
Credit to the Mathlib contributors, including Michael Stoll for duality.
Syxtek (@Atlascassiel), with Codex.
-/

noncomputable section

namespace Syxtek.CohenLenstra.RankSliceDomination

open scoped BigOperators Classical

private noncomputable def charactersInRoots (n : ℕ) (A : Type*) [CommGroup A] :
    (A →* rootsOfUnity n ℂ) ≃ {f : A →* ℂˣ // ∀ x, (f x)^n = 1} where
  toFun f := ⟨(rootsOfUnity n ℂ).subtype.comp f, fun x => (f x).property⟩
  invFun f := f.val.codRestrict (rootsOfUnity n ℂ) f.property
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

theorem card_characters_in_roots (n : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* rootsOfUnity n ℂ) = Nat.card (powMonoidHom n : A →* A).ker := by
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  let tr : {f : A →* ℂˣ // ∀ x, (f x)^n = 1} ≃
      (powMonoidHom n : A →* A).ker :=
    Equiv.subtypeEquiv e.toEquiv (fun x => by
      change (∀ a, (x a)^n = 1) ↔ (e x)^n = 1
      rw [← map_pow, e.map_eq_one_iff]
      exact ⟨fun h => MonoidHom.ext (fun a => by simpa using h a),
        fun h a => by simpa using congrArg (fun f : A →* ℂˣ => f a) h⟩)
  exact Nat.card_congr ((charactersInRoots n A).trans tr)

abbrev CyclicFactors (p : ℕ) {ι : Type} (j : ι → ℕ) :=
  (i : ι) → Multiplicative (ZMod (p ^ j i))

private theorem card_cyclic_factor (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card,ZMod.card]

private def homPiEquiv (A : Type*) [Group A] {ι : Type*} (C : ι → Type*) [∀ i, Group (C i)] :
    (A →* ((i : ι) → C i)) ≃ ((i : ι) → A →* C i) where
  toFun f i := (Pi.evalMonoidHom C i).comp f
  invFun f := MonoidHom.pi f
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := funext fun _ => MonoidHom.ext fun _ => rfl

theorem card_homs_cyclic_factors (p : ℕ) [NeZero p] {ι : Type} [Fintype ι] (j : ι → ℕ)
    (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* CyclicFactors p j) = ∏ i, Nat.card (powMonoidHom (p ^ j i) : A →* A).ker := by
  let C (i : ι) := Multiplicative (ZMod (p ^ j i))
  rw [Nat.card_congr (homPiEquiv A C),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let e : C i ≃* rootsOfUnity (p ^ j i) ℂ := mulEquivOfCyclicCardEq
    ((card_cyclic_factor _).trans (Complex.card_rootsOfUnity _).symm)
  rw [Nat.card_congr e.monoidHomCongrRightEquiv,card_characters_in_roots]

theorem exists_equiv_cyclic_factors (p : ℕ) [Fact p.Prime] (B : Type*) [CommGroup B]
    [Finite B] (hg : IsPGroup p B) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → ℕ), Nonempty (B ≃* CyclicFactors p j) := by
  classical
  obtain ⟨ι,_,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
  have powers (i : ι) : ∃ k, n i = p ^ k := by
    let C (i : ι) := Multiplicative (ZMod (n i))
    let q := Pi.evalMonoidHom C i
    have hq : Function.Surjective q := fun a => ⟨Pi.mulSingle i a, Pi.mulSingle_eq_same i a⟩
    let : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
    obtain ⟨k,hk⟩ := (hg.of_surjective (q.comp e.toMonoidHom) (hq.comp e.surjective)).exists_card_eq
    exact ⟨k,(card_cyclic_factor (n i)).symm.trans hk⟩
  choose j hj using powers
  let ef (i : ι) : Multiplicative (ZMod (n i)) ≃* Multiplicative (ZMod (p ^ j i)) := by
    rw [← hj i]
  exact ⟨ι,inferInstance,j,⟨e.trans (MulEquiv.piCongrRight ef)⟩⟩

private theorem torsion_product_bound (A : Type*) [CommGroup A] [Finite A] (m n : ℕ) :
    Nat.card (powMonoidHom (m*n) : A →* A).ker ≤
      Nat.card (powMonoidHom m : A →* A).ker * Nat.card (powMonoidHom n : A →* A).ker := by
  let K := (powMonoidHom (m*n) : A →* A).ker
  let f : K →* A := (powMonoidHom m).comp K.subtype
  have hr : f.range ≤ (powMonoidHom n : A →* A).ker := by
    rintro _ ⟨y,rfl⟩
    change ((y.val)^m)^n = 1
    rw [← pow_mul]
    exact y.property
  let incl (y : f.ker) : (powMonoidHom m : A →* A).ker := ⟨y.val.val,y.property⟩
  have hinj : Function.Injective incl := fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun z : (powMonoidHom m : A →* A).ker => z.val) h))
  have hc := f.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv] at hc
  change Nat.card K ≤ _
  rw [hc,mul_comm]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective incl hinj) (Subgroup.card_le_of_le hr)

private theorem layer_growth (p : ℕ) (A : Type*) [CommGroup A] [Finite A] (i : ℕ) :
    Nat.card (powMonoidHom (p^i) : A →* A).ker ≤ Nat.card (powMonoidHom p : A →* A).ker ^ i := by
  induction i with
  | zero =>
    have h : (powMonoidHom 1 : A →* A).ker = ⊥ := by ext; simp
    rw [pow_zero,pow_zero,h,Subgroup.card_bot]
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact (torsion_product_bound A (p^i) p).trans (Nat.mul_le_mul_right _ ih)

private theorem quotient_growth (p : ℕ) [Fact p.Prime] (B : Type) [CommGroup B]
    [Finite B] (hg : IsPGroup p B) : ∃ e : ℕ, ∀ (A : Type) [CommGroup A] [Finite A],
      Nat.card {f : A →* B // Function.Surjective f} ≤ Nat.card (powMonoidHom p : A →* A).ker ^ e := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι,_,j,⟨iso⟩⟩ := exists_equiv_cyclic_factors p B hg
  refine ⟨∑ i, j i,?_⟩
  intro A _ _
  let : Finite (A →* B) :=
    Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective
  calc
    _ ≤ Nat.card (A →* B) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = Nat.card (A →* CyclicFactors p j) := Nat.card_congr iso.monoidHomCongrRightEquiv
    _ = _ := card_homs_cyclic_factors p j A
    _ ≤ ∏ i, Nat.card (powMonoidHom p : A →* A).ker ^ j i :=
      Finset.prod_le_prod' (fun i _ => layer_growth p A (j i))
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]

private theorem polynomial_domination (p b e : ℕ) (hp : 1 ≤ p) :
    ∃ k C : ℕ, ∀ t s : ℕ, 1 ≤ t → s ≤ t^e →
      (t+1)*(s+∏ i ∈ Finset.range b, (t-p^i)) ≤ C*(1+∏ i ∈ Finset.range k, (t-p^i)) := by
  let m := max b e
  let k := m+1
  let T := 2*p^k
  refine ⟨k,4*(T^k+2^k),?_⟩
  intro t s ht hs
  let F (j : ℕ) := ∏ i ∈ Finset.range j, (t-p^i)
  have fb : F b ≤ t^b := by
    calc
      _ ≤ ∏ _i ∈ Finset.range b, t := Finset.prod_le_prod' (fun _ _ => Nat.sub_le _ _)
      _ = t^b := by simp
  have smallS : s ≤ t^m := hs.trans (pow_le_pow_right₀ ht (le_max_right _ _))
  have smallF : F b ≤ t^m := fb.trans (pow_le_pow_right₀ ht (le_max_left _ _))
  have major : (t+1)*(s+F b) ≤ 4*t^k := calc
    _ ≤ (2*t)*(2*t^m) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*t^k := by simp only [k,pow_succ]; ring
  change (t+1)*(s+F b) ≤ 4*(T^k+2^k)*(1+F k)
  apply major.trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  by_cases small : t ≤ T
  · have h := Nat.pow_le_pow_left small k
    nlinarith only [h, Nat.zero_le (2^k), Nat.zero_le ((T^k+2^k)*F k)]
  · have per (i : ℕ) (hi : i ∈ Finset.range k) : t ≤ 2*(t-p^i) := by
      have v : p^i ≤ p^k := pow_le_pow_right₀ hp (Finset.mem_range.mp hi).le
      dsimp [T] at small
      omega
    have bound : t^k ≤ 2^k * F k := calc
      _ = ∏ _i ∈ Finset.range k, t := by simp
      _ ≤ ∏ i ∈ Finset.range k, (2*(t-p^i)) := Finset.prod_le_prod' per
      _ = 2^k * F k := by rw [Finset.prod_mul_distrib]; simp [F]
    nlinarith only [bound, Nat.zero_le (T^k*F k), Nat.zero_le (T^k), Nat.zero_le (2^k)]

end Syxtek.CohenLenstra.RankSliceDomination

open Syxtek.CohenLenstra.RankSliceDomination
open scoped BigOperators Classical

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R2.H3 := by
  intro p _ _ B hB hg
  classical
  let : Finite B := hB
  let b := Nat.log p (Nat.card (powMonoidHom p : B →* B).ker)
  obtain ⟨e,bound⟩ := quotient_growth p B hg
  obtain ⟨k,C,major⟩ := polynomial_domination p b e (Fact.out : p.Prime).one_lt.le
  refine ⟨k,C,Nat.cast_nonneg _,?_⟩
  intro A _ _
  let t := Nat.card (powMonoidHom p : A →* A).ker
  let s := Nat.card {f : A →* B // Function.Surjective f}
  let F (i : ℕ) := ∏ j ∈ Finset.range i, (t-p^j)
  have hnat : (t+1)*(s+F b) ≤ C*(1+F k) :=
    major t s Nat.card_pos (bound A)
  change ((t : ℝ)+1)*|(s : ℝ)-(F b : ℝ)| ≤ (C : ℝ)*(1+(F k : ℝ))
  have hsum : |(s : ℝ)-(F b : ℝ)| ≤ (s : ℝ)+(F b : ℝ) := by
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) (F b)]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (t : ℝ)+1)).trans
  exact_mod_cast hnat

end
