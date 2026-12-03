import QuadraticPrimeRoots
import QuadraticIdealConvolution

/-!
# Prime-power ideal counts

In a normal form of index p^(k+2), either c=1 or p divides c.
In the second case dividing c by p lowers the index by p².
This accounts for ideals that the primitive congruence misses.
-/

namespace CohenLenstraWork.QuadraticIdealCoefficients

open NumberField CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticCongruence
open CohenLenstraWork.QuadraticIntegralCoordinates CohenLenstraWork.KroneckerArithmetic
open scoped NumberField BigOperators

private theorem params_ext {u v : ℤ} {n : ℕ} {x y : Parameters u v n}
    (hc : x.c=y.c) (ha : x.a=y.a) (ht : x.t=y.t) : x=y := by
  cases x; cases y; simp_all

private def primitive {u v : ℤ} {n : ℕ} (hn : 0 < n) (x : Roots u v n) : Parameters u v n :=
  ⟨1,n,x.val.val,by decide,hn,x.val.isLt,by simp,x.property⟩

private theorem primitive_injective {u v : ℤ} {n : ℕ} (hn : 0 < n) :
    Function.Injective (primitive (u := u) (v := v) hn) :=
  fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg Parameters.t h))

private theorem primitive_of_one {u v : ℤ} {n : ℕ} (hn : 0 < n) (x : Parameters u v n)
    (hc : x.c=1) : ∃ t, primitive hn t = x := by
  rcases x with ⟨c,a,t,cp,ap,tl,idx,root⟩
  change c=1 at hc
  subst c
  simp at idx
  subst a
  exact ⟨⟨⟨t,tl⟩,root⟩,rfl⟩

theorem squarefree_index (u v : ℤ) (n : ℕ) (hn : 0 < n) (hs : Squarefree n) :
    Nat.card (Parameters u v n) = rootCount u v n := by
  apply Nat.card_congr (Equiv.ofBijective (primitive hn) ⟨primitive_injective hn,?_⟩).symm
  intro x
  apply primitive_of_one hn x
  apply Nat.isUnit_iff.mp
  exact hs x.c ⟨x.a,x.index_eq.symm.trans (by ring)⟩

private def scale {u v : ℤ} {p k : ℕ} (hp : Nat.Prime p) (x : Parameters u v (p^k)) :
    Parameters u v (p^(k+2)) :=
  ⟨p*x.c,x.a,x.t,Nat.mul_pos hp.pos x.c_pos,x.a_pos,x.t_lt,by
    calc x.a*(p*x.c)^2 = (x.a*x.c^2)*p^2 := by ring
         _ = p^(k+2) := by rw [x.index_eq,pow_add],x.root⟩

private def assemble (u v : ℤ) (p k : ℕ) (hp : Nat.Prime p) :
    Roots u v (p^(k+2)) ⊕ Parameters u v (p^k) → Parameters u v (p^(k+2)) :=
  Sum.elim (primitive (pow_pos hp.pos _)) (scale hp)

private theorem assemble_bijective (u v : ℤ) (p k : ℕ) (hp : Nat.Prime p) :
    Function.Bijective (assemble u v p k hp) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (primitive_injective _ h)
      | inr y =>
        have hc : 1=p*y.c := congrArg Parameters.c h
        have lb := Nat.le_mul_of_pos_right p y.c_pos
        have := hp.two_le
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hc : p*x.c=1 := congrArg Parameters.c h
        have lb := Nat.le_mul_of_pos_right p x.c_pos
        have := hp.two_le
        omega
      | inr y =>
        apply congrArg Sum.inr
        exact params_ext (Nat.eq_of_mul_eq_mul_left hp.pos (congrArg Parameters.c h))
          (congrArg (Parameters.a (n := p^(k+2))) h) (congrArg (Parameters.t (n := p^(k+2))) h)
  · intro x
    by_cases hc : x.c=1
    · obtain ⟨t,ht⟩ := primitive_of_one (pow_pos hp.pos _) x hc
      exact ⟨.inl t,ht⟩
    · rcases x with ⟨c,a,t,cp,ap,tl,idx,root⟩
      change c ≠ 1 at hc
      have divides : c ∣ p^(k+2) := ⟨a*c,by rw [← idx]; ring⟩
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp divides
      have pc : p ∣ c := by
        cases j with
        | zero => simp_all
        | succ j => rw [hj]; exact dvd_pow_self p (by omega)
      obtain ⟨e,rfl⟩ := pc
      have ep : 0 < e := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at cp)
      have small : a*e^2=p^k := by
        apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2)
        calc (a*e^2)*p^2 = a*(p*e)^2 := by ring
             _ = p^(k+2) := idx
             _ = p^k*p^2 := pow_add _ _ _
      exact ⟨.inr ⟨e,a,t,ep,ap,tl,small,root⟩,rfl⟩

theorem prime_recurrence (u v : ℤ) (p k : ℕ) (hp : Nat.Prime p) :
    Nat.card (Parameters u v (p^(k+2))) =
      rootCount u v (p^(k+2)) + Nat.card (Parameters u v (p^k)) := by
  classical
  let _ := finite_parameters u v (p^k) (pow_ne_zero _ hp.ne_zero)
  rw [Nat.card_congr (Equiv.ofBijective _ (assemble_bijective u v p k hp)).symm,Nat.card_sum]
  rfl

theorem parameters_prime_power (d : ℤ) (hs : Squarefree d) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Nat.card (Parameters (U d) (V d) (p^k)) : ℤ) =
      ∑ i ∈ Finset.range (k+1), (symbol (quadFundDisc d) p)^i := by
  have hp := (Fact.out : p.Prime)
  let Q (j : ℕ) := (Nat.card (Parameters (U d) (V d) (p^j)) : ℤ) =
    ∑ i ∈ Finset.range (j+1), (symbol (quadFundDisc d) p)^i
  have both (j : ℕ) : Q j ∧ Q (j+1) := by
    induction j with
    | zero =>
      constructor
      · simp [Q,squarefree_index _ _ 1 Nat.zero_lt_one squarefree_one,root_count_one]
      · simpa [Q,Finset.sum_range_succ,squarefree_index _ _ p hp.pos hp.squarefree] using
          field_roots_prime d p
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      change (Nat.card (Parameters (U d) (V d) (p^(j+2))) : ℤ) = _
      rw [prime_recurrence _ _ p j hp,Nat.cast_add,field_roots_prime_power d hs p (j+1),ih.1]
      rw [Finset.sum_range_succ (n := j+1+1),Finset.sum_range_succ (n := j+1)]
      ring
  exact (both k).1

/-- The coefficient counts actual ideals of the full ring of integers. -/
theorem field_ideals_prime_power (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (Nat.card {I : Ideal (𝓞 (K d)) // Ideal.absNorm I = p^k} : ℤ) =
      ∑ i ∈ Finset.range (k+1), (symbol (quadFundDisc d) p)^i := by
  rw [field_ideal_count d _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  exact parameters_prime_power d Fact.out p k

end CohenLenstraWork.QuadraticIdealCoefficients
