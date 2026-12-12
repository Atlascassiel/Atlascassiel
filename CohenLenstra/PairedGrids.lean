module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.PairedGrids

theorem skip_gap (p i j : ℕ) (hi : i < p) (hj : 1 ≤ j) (hu : j < p) :
    let k := if i+j < p then j else j+1
    1 ≤ k ∧ k ≤ p ∧ i+k ≠ p ∧
      (if i+k < p then k else k-1) = j := by
  grind

theorem fill_gap (p i k : ℕ) (hi : i < p) (hk : 1 ≤ k) (hu : k ≤ p) (hne : i+k ≠ p) :
    let j := if i+k < p then k else k-1
    1 ≤ j ∧ j < p ∧ (if i+j < p then j else j+1) = k := by
  grind

variable {R : Type*} [CommRing R]

theorem displacement (p i j u : R) :
    p*(i*(p+1)+j+u)-(p+1)*(i*p+j) = p*u-j := by ring

theorem cancel_means (p M A X Y Z W : R) :
    ((p*(p+1)*M+X) - (p*M+Y) - ((p+1)*M+Z) + A) -
      ((p^2*M+W) - (p*M+Y)) = A-M + X-W-Z := by ring

theorem cubic_error (a b c d t h : R) :
    let f := fun x => a*x^3+b*x^2+c*x+d
    f (t+h)-f (t-h)-2*h*(3*a*t^2+2*b*t+c) = 2*a*h^3 := by ring

theorem positive_tail (A M C : ℤ) (ha : 0 ≤ A) (hm : 0 ≤ M) (hc : M ≤ C) :
    A-M-max (-C) (min C (A-M)) = max 0 (A-M-C) := by omega

def mask (p z : ℕ) : ℤ :=
  1 + (if p*(p+1) ∣ z then (p:ℤ)*(p+1) else 0)
    - (if p^2 ∣ z then (p:ℤ)^2 else 0)
    - (if p+1 ∣ z then (p:ℤ)+1 else 0)

theorem unaltered (p z : ℕ) (h : ¬ p+1 ∣ z) (hs : ¬ p^2 ∣ z) :
    mask p z = 1 :=
  have ht : ¬ p*(p+1) ∣ z :=
    fun hz => h (dvd_trans (dvd_mul_left (p+1) p) hz)
  by simp [mask, h, hs, ht]

theorem mask_zero (p : ℕ) : mask p 0 = 0 := by
  simp only [mask, dvd_zero, if_true]
  ring

end Syxtek.CohenLenstra.PairedGrids

#print axioms Syxtek.CohenLenstra.PairedGrids.skip_gap
#print axioms Syxtek.CohenLenstra.PairedGrids.fill_gap
#print axioms Syxtek.CohenLenstra.PairedGrids.displacement
#print axioms Syxtek.CohenLenstra.PairedGrids.cancel_means
#print axioms Syxtek.CohenLenstra.PairedGrids.cubic_error
#print axioms Syxtek.CohenLenstra.PairedGrids.positive_tail
#print axioms Syxtek.CohenLenstra.PairedGrids.unaltered
#print axioms Syxtek.CohenLenstra.PairedGrids.mask_zero
