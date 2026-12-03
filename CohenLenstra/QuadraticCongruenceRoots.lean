import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# Quadratic congruences in ideal counting

The roots below use the same bounded integer representatives as the
ideal parameters. At odd primes the first count is a Legendre symbol.
At coprime moduli the Chinese remainder theorem multiplies the counts.
-/

namespace CohenLenstraWork.QuadraticCongruence

def value {R : Type*} [CommRing R] (u v : ℤ) (x : R) : R := x^2 + u*x + v

abbrev Roots (u v : ℤ) (m : ℕ) := {t : Fin m // (m : ℤ) ∣ value u v (t.val : ℤ)}

abbrev ModularRoots (u v : ℤ) (m : ℕ) := {x : ZMod m // value u v x = 0}

noncomputable def rootCount (u v : ℤ) (m : ℕ) := Nat.card (Roots u v m)

theorem value_mod_eq_zero (u v x : ℤ) (m : ℕ) :
    value u v (x : ZMod m) = 0 ↔ (m : ℤ) ∣ value u v x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [value]

theorem value_dvd_remainder (u v : ℤ) (x m : ℕ) :
    (m : ℤ) ∣ value u v ((x%m : ℕ) : ℤ) ↔ (m : ℤ) ∣ value u v (x : ℤ) := by
  rw [← value_mod_eq_zero, ← value_mod_eq_zero]
  simp only [Int.cast_natCast,ZMod.natCast_mod]

/-- The bounded and residue-ring forms of the root condition agree. -/
def rootsEquiv (u v : ℤ) (m : ℕ) [NeZero m] : Roots u v m ≃ ModularRoots u v m where
  toFun t := ⟨(t.val.val : ZMod m),by
    simpa only [Int.cast_natCast] using (value_mod_eq_zero u v t.val.val m).mpr t.property⟩
  invFun x := ⟨⟨x.val.val,x.val.val_lt⟩,(value_mod_eq_zero u v x.val.val m).mp (by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using x.property)⟩
  left_inv t := Subtype.ext (Fin.ext (ZMod.val_natCast_of_lt t.val.isLt))
  right_inv x := Subtype.ext (ZMod.natCast_zmod_val _)

theorem root_count_one (u v : ℤ) : rootCount u v 1 = 1 := by
  let _ : Nonempty (Roots u v 1) := ⟨⟨0,by simp⟩⟩
  exact Nat.card_unique

private theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u v : ℤ) (x : R) : f (value u v x) = value u v (f x) := by simp [value]

private def rootPair {R S : Type*} [CommRing R] [CommRing S] (u v : ℤ) :
    {x : R × S // value u v x = 0} ≃
      {x : R // value u v x = 0} × {y : S // value u v y = 0} where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩)
  invFun y := ⟨(y.1.val,y.2.val),Prod.ext y.1.property y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem root_count_coprime (u v : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    rootCount u v (m*n) = rootCount u v m * rootCount u v n := by
  let e := ZMod.chineseRemainder hc
  have condition (x : ZMod (m*n)) : value u v x = 0 ↔ value u v (e x) = 0 := by
    change _ ↔ value u v (e.toRingHom x) = 0
    rw [← map_value e.toRingHom]
    exact (map_eq_zero_iff e.toRingHom e.injective).symm
  let crt := (rootsEquiv u v (m*n)).trans <|
    (e.toEquiv.subtypeEquiv condition).trans <| (rootPair u v).trans
      ((rootsEquiv u v m).symm.prodCongr (rootsEquiv u v n).symm)
  exact (Nat.card_congr crt).trans (Nat.card_prod _ _)

theorem square_discriminant {R : Type*} [CommRing R] (u v : ℤ) (x : R) :
    (2*x+u)^2 - ((u^2-4*v : ℤ) : R) = 4 * value u v x := by
  simp only [value,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
  ring

private def oddRootEquiv (u v : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ModularRoots u v p ≃ {x : ZMod p // x^2 = ((u^2-4*v : ℤ) : ZMod p)} := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  refine
    { toFun := fun x ↦ ⟨2*x.val+u,?_⟩
      invFun := fun y ↦ ⟨(y.val-u)/2,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := square_discriminant u v x.val
    rw [x.property,mul_zero] at h
    exact sub_eq_zero.mp h
  · have h := square_discriminant u v ((y.val-u)/2)
    have same : 2*((y.val-u)/2)+(u : ZMod p) = y.val := by field_simp; ring
    rw [same,y.property,sub_self] at h
    apply (mul_eq_zero.mp h.symm).resolve_left
    exact_mod_cast (show (2 : ZMod p)*2 ≠ 0 from mul_ne_zero h2 h2)
  · intro x
    apply Subtype.ext
    change (2*x.val+u-u)/2 = x.val
    field_simp
    ring
  · intro y
    apply Subtype.ext
    change 2*((y.val-u)/2)+u = y.val
    field_simp
    ring

theorem root_count_odd_prime (u v : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (rootCount u v p : ℤ) = 1 + legendreSym p (u^2-4*v) := by
  classical
  have c := Nat.card_congr ((rootsEquiv u v p).trans (oddRootEquiv u v p hp))
  rw [rootCount,c,Nat.card_eq_fintype_card,add_comm,← legendreSym.card_sqrts p hp,
    Set.toFinset_card]
  rfl

end CohenLenstraWork.QuadraticCongruence
