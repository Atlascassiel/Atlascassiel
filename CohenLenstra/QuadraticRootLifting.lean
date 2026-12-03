import QuadraticCongruenceRoots

/-!
# Lifting the roots of an integral quadratic polynomial

At a root with invertible derivative, exactly one next base-p digit lifts
the congruence. This also applies at two when the linear coefficient is odd.
-/

namespace CohenLenstraWork.QuadraticCongruence

theorem lift_digit_iff (u v t s q : ℤ) {p m : ℕ} (hm : m ≠ 0) (pm : p ∣ m)
    (ht : value u v t = (m : ℤ)*q) :
    ((p*m : ℕ) : ℤ) ∣ value u v (t+m*s) ↔ (p : ℤ) ∣ q+(2*t+u)*s := by
  have expansion : value u v (t+m*s) = (m : ℤ)*(q+(2*t+u)*s+m*s^2) := by
    unfold value at ht ⊢
    linear_combination ht
  have mne : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  rw [expansion,Nat.cast_mul,mul_comm (p : ℤ),mul_dvd_mul_iff_left mne]
  exact dvd_add_left ((Int.ofNat_dvd.mpr pm).mul_right (s^2))

/-- The lift digit is the unique solution of one linear equation over the prime field. -/
theorem unique_lift_digit (u v t : ℤ) (p m : ℕ) [Fact p.Prime] (hm : m ≠ 0)
    (pm : p ∣ m) (root : (m : ℤ) ∣ value u v t) (simple : ¬(p : ℤ) ∣ 2*t+u) :
    ∃! k : Fin p, ((p*m : ℕ) : ℤ) ∣ value u v (t+(m : ℤ)*(k.val : ℤ)) := by
  obtain ⟨q,hq⟩ := root
  let d := 2*t+u
  have dn : (d : ZMod p) ≠ 0 := by
    exact fun h ↦ simple ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  let z : ZMod p := -(q : ZMod p)/(d : ZMod p)
  have test (k : Fin p) :
      ((p*m : ℕ) : ℤ) ∣ value u v (t+(m : ℤ)*(k.val : ℤ)) ↔ (k.val : ZMod p) = z := by
    rw [lift_digit_iff u v _ _ _ hm pm hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((q+d*(k.val : ℤ) : ℤ) : ZMod p) = 0 ↔ _ = -(q : ZMod p)/(d : ZMod p)
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,eq_div_iff dn]
    constructor <;> intro h <;> linear_combination h
  refine ⟨⟨z.val,z.val_lt⟩,(test _).mpr (ZMod.natCast_zmod_val _),?_⟩
  intro k hk
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt k.isLt] using congrArg ZMod.val ((test k).mp hk)

private def reduceRoot (u v : ℤ) (p m : ℕ) (hm : 0 < m) : Roots u v (p*m) → Roots u v m :=
  fun x ↦ ⟨⟨x.val.val%m,Nat.mod_lt _ hm⟩,(value_dvd_remainder _ _ _ _).mpr <|
    (show (m : ℤ) ∣ ((p*m : ℕ) : ℤ) by exact_mod_cast dvd_mul_left m p).trans x.property⟩

/-- If all roots modulo m have derivative prime to p, reduction from p m
to m is a bijection. The lower modulus must already contain a factor p. -/
theorem simple_root_count (u v : ℤ) (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (pm : p ∣ m)
    (simple : ∀ t : Roots u v m, ¬(p : ℤ) ∣ 2*(t.val.val : ℤ)+u) :
    rootCount u v (p*m) = rootCount u v m := by
  let low := reduceRoot u v p m hm
  let high (s : Roots u v (p*m)) : Fin p :=
    ⟨s.val.val/m,(Nat.div_lt_iff_lt_mul hm).mpr s.val.isLt⟩
  have join (s : Roots u v (p*m)) : (low s).val.val + m*(high s).val = s.val.val :=
    Nat.mod_add_div _ _
  have lifts (t : Roots u v m) : ∃! k : Fin p, ((p*m : ℕ) : ℤ) ∣
      value u v ((t.val.val+m*k.val : ℕ) : ℤ) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using
      unique_lift_digit u v (t.val.val : ℤ) p m hm.ne' pm t.property (simple t)
  have valid (s : Roots u v (p*m)) : ((p*m : ℕ) : ℤ) ∣
      value u v (((low s).val.val+m*(high s).val : ℕ) : ℤ) := by
    rw [join]
    exact s.property
  apply Nat.card_congr (Equiv.ofBijective low ?_)
  constructor
  · intro x y he
    have digits : high x = high y := (lifts (low x)).unique (valid x) (he ▸ valid y)
    apply Subtype.ext
    apply Fin.ext
    calc
      _ = (low x).val.val+m*(high x).val := (join x).symm
      _ = (low y).val.val+m*(high y).val := by rw [he,digits]
      _ = _ := join y
  · intro t
    obtain ⟨k,hk,_⟩ := lifts t
    have cap := Nat.mul_le_mul_left m (show k.val+1 ≤ p from k.isLt)
    have lt : t.val.val+m*k.val < p*m := by
      have := t.val.isLt
      nlinarith
    refine ⟨⟨⟨t.val.val+m*k.val,lt⟩,hk⟩,Subtype.ext (Fin.ext ?_)⟩
    change (t.val.val+m*k.val)%m = t.val.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.val.isLt]

/-- For unramified primes, the completed square prevents a zero derivative
at any root, at all higher powers as well. -/
theorem simple_of_discriminant (u v t : ℤ) (p m : ℕ) [Fact p.Prime] (pm : p ∣ m)
    (root : (m : ℤ) ∣ value u v t) (unramified : ¬(p : ℤ) ∣ u^2-4*v) :
    ¬(p : ℤ) ∣ 2*t+u := by
  intro divides
  apply unramified
  have a := dvd_pow divides (show 2 ≠ 0 by decide)
  have b := ((Int.ofNat_dvd.mpr pm).trans root).mul_left 4
  have eqn := square_discriminant u v t
  change (2*t+u)^2-(u^2-4*v) = 4*value u v t at eqn
  rw [show u^2-4*v = (2*t+u)^2-4*value u v t by linarith only [eqn]]
  exact dvd_sub a b

theorem root_count_unramified_power (u v : ℤ) (p : ℕ) [Fact p.Prime]
    (unramified : ¬(p : ℤ) ∣ u^2-4*v) (k : ℕ) :
    rootCount u v (p^(k+1)) = rootCount u v p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' p (k+1)]
    have pm : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
    refine (simple_root_count u v p _ (pow_pos (Fact.out : p.Prime).pos _) pm ?_).trans ih
    exact fun t ↦ simple_of_discriminant _ _ _ _ _ pm t.property unramified

end CohenLenstraWork.QuadraticCongruence
