import QuadraticIdealParameters
import QuadraticCongruenceRoots
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Multiplicativity of the quadratic ideal count

For positive n each divisor pair (a,b) with ab=n contributes one
copy of the roots modulo a for each natural c with c²=b.
-/

namespace CohenLenstraWork.QuadraticIdealCoefficients

open CohenLenstraWork.QuadraticIdealLattice CohenLenstraWork.QuadraticCongruence
open scoped BigOperators

abbrev SquareRoots (b : ℕ) := {c : ℕ // c^2 = b}

instance (b : ℕ) : Subsingleton (SquareRoots b) :=
  ⟨fun x y ↦ Subtype.ext (Nat.pow_left_injective (by decide : 2 ≠ 0)
    (x.property.trans y.property.symm))⟩

private abbrev Fibers (u v : ℤ) (n : ℕ) :=
  (w : ↥n.divisorsAntidiagonal) × Roots u v w.val.1 × SquareRoots w.val.2

private def toFibers {u v : ℤ} {n : ℕ} (hn : n ≠ 0) (x : Parameters u v n) : Fibers u v n :=
  ⟨⟨(x.a,x.c^2),Nat.mem_divisorsAntidiagonal.mpr ⟨x.index_eq,hn⟩⟩,
    ⟨⟨x.t,x.t_lt⟩,x.root⟩,⟨x.c,rfl⟩⟩

private def fromFibers {u v : ℤ} {n : ℕ} (f : Fibers u v n) : Parameters u v n := by
  rcases f with ⟨⟨⟨a,b⟩,hb⟩,⟨⟨t,ht⟩,hr⟩,⟨c,hc⟩⟩
  have hab : a*b=n := (Nat.mem_divisorsAntidiagonal.mp hb).1
  have hn : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hb).2
  refine ⟨c,a,t,?_,?_,ht,by rw [hc,hab],hr⟩
  · by_contra! hz
    simp [show c=0 by omega] at hc
    simp [← hc] at hab
    omega
  · by_contra! hz
    simp [show a=0 by omega] at hab
    omega

private def fibersEquiv (u v : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Parameters u v n ≃ Fibers u v n where
  toFun := toFibers hn
  invFun := fromFibers
  left_inv x := by cases x; rfl
  right_inv f := by
    rcases f with ⟨⟨⟨a,b⟩,hb⟩,⟨⟨t,ht⟩,hr⟩,⟨c,hc⟩⟩
    cases hc
    rfl

theorem finite_parameters (u v : ℤ) (n : ℕ) (hn : n ≠ 0) : Finite (Parameters u v n) := by
  classical
  exact Finite.of_equiv _ (fibersEquiv u v n hn).symm

private theorem card_square_roots (b : ℕ) :
    Nat.card (SquareRoots b) = if IsSquare b then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨c,hc⟩ := h
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨c,by simpa [pow_two] using hc.symm⟩⟩⟩
  · exact Nat.card_eq_zero.mpr (.inl ⟨fun x ↦ h ⟨x.val,by simpa [pow_two] using x.property.symm⟩⟩)

noncomputable def rootFunction (u v : ℤ) : ArithmeticFunction ℕ :=
  ⟨rootCount u v,by simp [rootCount,Roots]⟩

def squareFunction : ArithmeticFunction ℕ :=
  ⟨fun n ↦ if n=0 then 0 else if IsSquare n then 1 else 0,rfl⟩

theorem parameters_convolution (u v : ℤ) (n : ℕ) (hn : n ≠ 0) :
    Nat.card (Parameters u v n) = (rootFunction u v * squareFunction) n := by
  classical
  rw [Nat.card_congr (fibersEquiv u v n hn),Nat.card_sigma,ArithmeticFunction.mul_apply]
  simp only [Nat.card_prod,card_square_roots]
  change (∑ x ∈ n.divisorsAntidiagonal.attach,
    (fun y : ℕ × ℕ ↦ Nat.card (Roots u v y.1) * (if IsSquare y.2 then 1 else 0)) x.val) = _
  rw [Finset.sum_attach n.divisorsAntidiagonal
    (fun y : ℕ × ℕ ↦ Nat.card (Roots u v y.1) * (if IsSquare y.2 then 1 else 0))]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hab,hn'⟩ := Nat.mem_divisorsAntidiagonal.mp hw
  have nz : w.2 ≠ 0 := fun h ↦ hn (by simpa [h] using hab.symm)
  simp [rootFunction,squareFunction,nz,rootCount]

theorem root_multiplicative (u v : ℤ) : (rootFunction u v).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨root_count_one u v,?_⟩
  intro m n hm hn hc
  let _ : NeZero m := ⟨hm⟩
  let _ : NeZero n := ⟨hn⟩
  exact root_count_coprime u v hc

private theorem square_coprime {m n : ℕ} (hc : m.Coprime n) :
    IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · rintro ⟨c,he⟩
    have he' : m*n = c^2 := by simpa only [pow_two] using he
    have leftUnit : IsUnit (gcd m n) := by change IsUnit (Nat.gcd m n); rw [hc.gcd_eq_one]; exact isUnit_one
    have rightUnit : IsUnit (gcd n m) := by change IsUnit (Nat.gcd n m); rw [hc.symm.gcd_eq_one]; exact isUnit_one
    obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow leftUnit he'
    obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow rightUnit ((Nat.mul_comm n m).trans he')
    exact ⟨⟨a,by simpa [pow_two] using ha⟩,⟨b,by simpa [pow_two] using hb⟩⟩
  · exact fun ⟨hm,hn⟩ ↦ hm.mul hn

theorem square_multiplicative : squareFunction.IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by decide,?_⟩
  intro m n hm hn hc
  simp only [squareFunction,ArithmeticFunction.coe_mk,hm,hn,Nat.mul_ne_zero hm hn,
    if_false,square_coprime hc]
  split_ifs <;> simp_all

end CohenLenstraWork.QuadraticIdealCoefficients
