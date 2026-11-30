import Mathlib

/-! # Detecting two independent torsion classes by their possible low-degree relations -/

namespace Syxtek.CohenLenstra

theorem odd_pair_norms {R : Type*} [CommRing R] (A B k : R) :
    (A+B)^2 - (A^2-(k+2)*A*B+B^2) = (k+4)*A*B ∧
    (A-B)^2 - (A^2-(k+2)*A*B+B^2) = k*A*B := by
  constructor <;> ring

/-- Low-degree nonvanishing and the boundary with both coefficients positive detect the kernel. -/
theorem two_class_kernel {G : Type*} [AddCommGroup G] (P Q : G) (m : ℕ)
    (hP : m • P = 0) (hQ : m • Q = 0)
    (short : ∀ i j : ℕ, 0 < i+j → i+j < m → i • P + j • Q ≠ 0)
    (boundary : ∀ i j : ℕ, 0 < i → 0 < j → i+j = m → i • P + j • Q ≠ 0)
    {i j : ℕ} (hi : i < m) (hj : j < m) (rel : i • P + j • Q = 0) :
    i = 0 ∧ j = 0 := by
  by_cases small : i+j < m
  · by_contra! ne
    exact short i j (by omega) small rel
  by_cases edge : i+j = m
  · exact False.elim (boundary i j (by omega) (by omega) edge rel)
  have sumZero : ((m-i) • P + (m-j) • Q) + (i • P + j • Q) = 0 := by
    calc
      _ = ((m-i)+i) • P + ((m-j)+j) • Q := by simp only [add_nsmul]; abel
      _ = 0 := by rw [Nat.sub_add_cancel hi.le, Nat.sub_add_cancel hj.le, hP, hQ, add_zero]
  have comp : (m-i) • P + (m-j) • Q = 0 := by simpa only [rel, add_zero] using sumZero
  exact False.elim (short (m-i) (m-j) (by omega) (by omega) comp)

/-- Average the local survival factors for two choices of forbidden residue sets. -/
theorem averaged_local_sieve {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (t : ℚ) (allZeros origin : ι → ℚ) :
    (∑ u ∈ s.powerset, (∏ q ∈ u, (1-t)*(1-allZeros q)) *
      ∏ q ∈ s \ u, t*(1-origin q)) =
    ∏ q ∈ s, (1-((1-t)*allZeros q + t*origin q)) := by
  rw [← Finset.prod_add]
  apply Finset.prod_congr rfl
  intro q _
  ring

end Syxtek.CohenLenstra
