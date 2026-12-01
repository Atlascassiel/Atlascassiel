import CohenLenstra.OrderedQuotientCounts
import Mathlib.Tactic

/-! Measuring quotient counts on the subgroup of p-th powers.
Syxtek (@Atlascassiel), with Codex. The proof uses the sorted character
count from OrderedQuotientCounts and Mathlib's first isomorphism theorem. -/

namespace Syxtek.CohenLenstra.PowerSubgroupMoments

open scoped BigOperators Classical

abbrev Powers (p : ℕ) (A : Type*) [CommGroup A] := (powMonoidHom p : A →* A).range

/-- Raising to the p-th power maps the pn-torsion onto the n-torsion in its
image. Every fiber has size equal to the p-torsion. No primality is needed. -/
theorem torsion_in_powers (p n : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (powMonoidHom (p*n) : A →* A).ker =
      Nat.card (powMonoidHom p : A →* A).ker *
      Nat.card (powMonoidHom n : Powers p A →* Powers p A).ker := by
  let K := (powMonoidHom (p*n) : A →* A).ker
  let h := (powMonoidHom p : A →* A)
  let f : K →* Powers p A := h.rangeRestrict.comp K.subtype
  have range_eq : f.range = (powMonoidHom n : Powers p A →* Powers p A).ker := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      apply Subtype.ext
      change ((a.val)^p)^n = 1
      rw [← pow_mul]
      exact a.property
    · intro hy
      obtain ⟨a,ha⟩ := y.property
      change a^p = y.val at ha
      have hn : y.val^n = 1 := congrArg Subtype.val hy
      exact ⟨⟨a,by change a^(p*n) = 1; rw [pow_mul,ha,hn]⟩,Subtype.ext ha⟩
  let kerEquiv : f.ker ≃ h.ker :=
    { toFun := fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩
      invFun := fun x => ⟨⟨x.val,by
        change x.val^(p*n) = 1
        rw [pow_mul,show x.val^p = 1 from x.property,one_pow]⟩,Subtype.ext x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eqn := f.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
      Nat.card_congr kerEquiv,range_eq,Nat.mul_comm] at eqn
  exact eqn

/-- Increase the exponent of every cyclic target factor by one. On a
rank-r source this multiplies the quotient count on pA by p^(r*k). -/
theorem surjections_lift_all_rows (p : ℕ) [Fact p.Prime] (A : Type*) [CommGroup A] [Finite A]
    (k : ℕ) (e : Fin k → ℕ) (he : Antitone e) :
    Nat.card {f : A →* RowProduct p (fun i => e i+1) // Function.Surjective f} =
      Nat.card (powMonoidHom p : A →* A).ker ^ k *
      Nat.card {f : Powers p A →* RowProduct p e // Function.Surjective f} := by
  let t := Nat.card (powMonoidHom p : A →* A).ker
  have he' : Antitone (fun i => e i+1) := fun _ _ h => Nat.add_le_add_right (he h) 1
  rw [card_ordered_surjections p A k _ he',card_ordered_surjections p (Powers p A) k e he]
  let u (i : Fin k) := Nat.card (powMonoidHom ((p^(e i))*p) : Powers p A →* Powers p A).ker
  let v (i : Fin k) := Nat.card (powMonoidHom (p^(e i)) : Powers p A →* Powers p A).ker
  calc
    _ = ∏ i : Fin k, t * (u i - p^(i : ℕ) * v i) := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : p^(e i+1)*p = p*(p^(e i)*p) := by rw [pow_succ',Nat.mul_assoc]
      rw [hi,pow_succ',torsion_in_powers p (p^(e i)*p) A,torsion_in_powers p (p^(e i)) A]
      change t*u i - p^(i : ℕ)*(t*v i) = t*(u i-p^(i : ℕ)*v i)
      rw [Nat.mul_sub]
      congr 1
      ac_rfl
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [t,u,v]

/-- Quotient counts evaluated on their target types form a triangular
matrix in order of group size. Its finite coefficient vector is unique. -/
theorem finite_weights_rigid (n : ℕ) (m : ℕ → ℕ → ℚ) (w : ℕ → ℚ)
    (lower : ∀ i < n, ∀ j < n, i < j → m i j = 0)
    (diag : ∀ i < n, m i i ≠ 0)
    (zero : ∀ i < n, ∑ j ∈ Finset.range n, m i j * w j = 0) :
    ∀ i < n, w i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have row := zero i hi
    have off (j : ℕ) (hj : j ∈ Finset.range n) (hne : j ≠ i) : m i j * w j = 0 := by
      rcases lt_or_gt_of_ne hne with hji | hij
      · rw [ih j hji (Finset.mem_range.mp hj),mul_zero]
      · rw [lower i hi j (Finset.mem_range.mp hj) hij,zero_mul]
    rw [Finset.sum_eq_single i off (fun hm => (hm (Finset.mem_range.mpr hi)).elim)] at row
    exact (mul_eq_zero.mp row).resolve_left (diag i hi)

/-- At three, the four moments on pA detect C9 x C3 in the rank-two
stratum. Here s and v count the factors of pA of lengths at least 1 and 2. -/
theorem mixed_rank_two_indicator (s v : ℕ) (hs : s ≤ 2) (hv : v ≤ s) :
    let x : ℚ := 3^s
    let y : ℚ := 3^v
    (x-1)/2 - x*(y-1)/6 - (x-1)*(x-3)/12 + x*(y-1)*(x-3)/36 =
      if s = 1 ∧ v = 0 then 1 else 0 := by
  interval_cases s <;> interval_cases v <;> norm_num

end Syxtek.CohenLenstra.PowerSubgroupMoments
