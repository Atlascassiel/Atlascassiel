import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! Exact reconstruction of an arbitrary Sylow numerator from a short list of
mixed moments, using the product of (p^i - x) for 1 <= i <= d. The modulus
has exponent 1 + ... + d. The arithmetic limit remains open.

Syxtek (Atlascassiel), with Codex. This file is standalone. It reuses the
finite Sylow argument from MapMarks.lean. -/

namespace Syxtek.TriangularMoments
open CohenLenstraHeuristics Filter NumberField
open scoped Classical NumberField
noncomputable section

variable (p d : ℕ)

def tri (d : ℕ) : ℕ := ∑ i ∈ Finset.range d, (i + 1)
def base : ℕ := p ^ tri d
def unitFactor : ℕ := ∏ i ∈ Finset.range d, (p ^ (i+1) - 1)
def weight (x : ℤ) : ℤ := ∏ i ∈ Finset.range d, ((p : ℤ) ^ (i+1) - x)

/-- Apply the coefficients of the weight to consecutive power sums. -/
def combine (p : ℕ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, v, j => v j
  | n+1, v, j => (p : ℤ)^(n+1) * combine p n v j - combine p n v (j+1)

theorem tri_twice : 2 * tri d = d * (d+1) := by
  induction d with
  | zero => simp [tri]
  | succ d ih =>
    rw [show tri (d+1) = tri d + (d+1) from Finset.sum_range_succ _ _, mul_add, ih]
    ring

theorem uses_first (v w : ℕ → ℤ) (j : ℕ)
    (h : ∀ t ≤ j + d, v t = w t) : combine p d v j = combine p d w j := by
  induction d generalizing j with
  | zero => exact h j (by omega)
  | succ d ih =>
    rw [combine, combine, ih j (fun t ht => h t (by omega)),
      ih (j+1) (fun t ht => h t (by omega))]

theorem combine_sum {ι : Type*} (s : Finset ι) (v : ι → ℕ → ℤ) (j : ℕ) :
    combine p d (fun k => ∑ i ∈ s, v i k) j = ∑ i ∈ s, combine p d (v i) j := by
  induction d generalizing j with
  | zero => simp [combine]
  | succ d ih =>
    simp only [combine, ih, Finset.mul_sum, Finset.sum_sub_distrib]

theorem combine_zero (j : ℕ) : combine p d (fun _ => 0) j = 0 := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => simp only [combine, ih, mul_zero, sub_self]

theorem combine_power (x : ℤ) (j : ℕ) :
    combine p d (fun k => x ^ k) j = x ^ j * weight p d x := by
  induction d generalizing j with
  | zero => simp [combine, weight]
  | succ d ih =>
    rw [combine, ih, ih, show weight p (d+1) x = weight p d x * ((p : ℤ)^(d+1)-x)
      from Finset.prod_range_succ _ _, pow_succ x j]
    ring

theorem weight_small {r : ℕ} (hr : 0 < r) (hd : r ≤ d) :
    weight p d ((p : ℤ)^r) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (show r-1 < d by omega))
    (by rw [Nat.sub_add_cancel hr, sub_self])

/-- Even ranks beyond the last interpolation node disappear at triangular precision. -/
theorem weight_large {r : ℕ} (hr : d < r) :
    (base p d : ℤ) ∣ weight p d ((p : ℤ)^r) := by
  have he : (base p d : ℤ) = ∏ i ∈ Finset.range d, (p : ℤ)^(i+1) := by
    rw [base, Nat.cast_pow, Finset.prod_pow_eq_pow_sum, tri]
  rw [he]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i hi =>
    dvd_sub (dvd_refl _) (pow_dvd_pow _ (le_trans (Finset.mem_range.mp hi) hr.le)))

theorem weight_positive_rank {r : ℕ} (hr : 0 < r) :
    weight p d ((p : ℤ)^r) ≡ 0 [ZMOD (base p d : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr <| (le_or_gt r d).elim
    (fun h => (weight_small p d hr h).symm ▸ dvd_zero _) (weight_large p d)

variable [Fact p.Prime]

theorem weight_unit : weight p d 1 = (unitFactor p d : ℤ) := by
  rw [unitFactor, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Int.ofNat_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_pow, Nat.cast_one]

theorem coprime_unit : (unitFactor p d).Coprime (base p d) := by
  have h : (unitFactor p d).Coprime p := by
    induction d with
    | zero => simp [unitFactor]
    | succ d ih =>
      rw [show unitFactor p (d+1) = unitFactor p d * (p^(d+1)-1)
        from Finset.prod_range_succ _ _]
      refine ih.mul_left (Nat.Coprime.symm ?_)
      have hp := (Fact.out : p.Prime)
      exact hp.coprime_iff_not_dvd.mpr fun hdiv => hp.not_dvd_one <|
        (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.pos) (dvd_pow_self _ d.succ_ne_zero)).mp hdiv
  exact h.pow_right _

/-- Use the Bezout coefficient to cancel the fixed unit before taking the remainder. -/
def decode (v : ℕ → ℤ) : ℕ :=
  (((unitFactor p d).gcdA (base p d) * combine p d v 0) % (base p d : ℤ)).toNat

theorem read_count (v : ℕ → ℤ) (n : ℕ) (hn : n < base p d)
    (he : combine p d v 0 ≡ (unitFactor p d : ℤ) * n [ZMOD (base p d : ℤ)]) :
    decode p d v = n := by
  let u := unitFactor p d
  let m := base p d
  have hbez : (1 : ℤ) = (u : ℤ) * u.gcdA m + (m : ℤ) * u.gcdB m := by
    have h := Nat.gcd_eq_gcd_ab u m
    rw [(coprime_unit p d).gcd_eq_one, Nat.cast_one] at h
    exact h
  have hinv : u.gcdA m * (u : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
    have h0 : (m : ℤ) * u.gcdB m ≡ 0 [ZMOD (m : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [mul_comm]
    simpa only [add_zero, ← hbez] using ((Int.ModEq.refl ((u : ℤ) * u.gcdA m)).add h0).symm
  have hn' : (n : ℤ) < (m : ℤ) := by exact_mod_cast hn
  have hmul : u.gcdA m * combine p d v 0 ≡ (n : ℤ) [ZMOD (m : ℤ)] := by
    apply (he.mul_left (u.gcdA m)).trans
    simpa only [mul_assoc, one_mul] using hinv.mul_right (n : ℤ)
  exact congrArg Int.toNat (Eq.trans hmul (Int.emod_eq_of_lt (Int.natCast_nonneg _) hn'))

def torsion (A : Type*) [CommGroup A] : ℕ :=
  Nat.card (powMonoidHom p : A →* A).ker

variable (G : Type*) [CommGroup G] [Finite G] (A : Type*) [CommGroup A] [Finite A]

theorem torsion_power : ∃ r : ℕ, torsion p A = p^r :=
  IsPGroup.iff_card.mp (show IsPGroup p (powMonoidHom p : A →* A).ker from
    fun x => ⟨1, by
      rw [pow_one]
      exact Subtype.ext (show (x : A)^p = 1 from x.property)⟩)

variable {A} in
theorem torsion_dvd (h : p ∣ Nat.card A) : p ∣ torsion p A :=
  let ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := A) p h
  let z : (powMonoidHom p : A →* A).ker := ⟨g, show g ^ p = 1 from hg ▸ pow_orderOf_eq_one g⟩
  have hz : orderOf z = p := (Subgroup.orderOf_coe z).symm.trans hg
  dvd_trans (dvd_of_eq hz.symm) (orderOf_dvd_natCard z)

variable {A} in
omit [Finite A] in
theorem torsion_unit (h : ¬ p ∣ Nat.card A) : torsion p A = 1 :=
  Subgroup.card_eq_one.mpr
    (le_bot_iff.mp fun x hx =>
      let hd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (show x ^ p = 1 from hx)
      (Nat.dvd_prime (Fact.out : p.Prime) |>.mp hd).elim
        (fun h1 => orderOf_eq_one_iff.mp h1)
        (fun h2 => False.elim (h (h2 ▸ orderOf_dvd_natCard x))))

omit [Finite A] in
theorem full_image (P : Sylow p A) (H : Subgroup A) (hp : IsPGroup p H)
    (h : ¬ p ∣ Nat.card (A ⧸ H)) : H = P.toSubgroup :=
  le_antisymm (hp.le_sylow_of_normal P) fun x hx =>
    let ⟨k,hk⟩ := P.isPGroup' (⟨x,hx⟩ : P)
    let y := QuotientGroup.mk' H x
    have power : y^(p^k) = 1 :=
      (map_pow (QuotientGroup.mk' H) x (p^k)).symm.trans
        ((congrArg (QuotientGroup.mk' H) (show x ^ (p^k) = 1 from congrArg Subtype.val hk)).trans
          (map_one (QuotientGroup.mk' H)))
    have cp := (Fact.out : p.Prime).coprime_pow_of_not_dvd (m := k) h
    have ho := Nat.eq_one_of_dvd_coprimes cp (orderOf_dvd_natCard y) (orderOf_dvd_of_pow_eq_one power)
    (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp ho)

def contribution (H : Subgroup A) (k : ℕ) : ℤ :=
  if Nonempty (G ≃* H) then (torsion p (A ⧸ H) : ℤ) ^ k else 0

/-- Each subgroup is counted once. The quotient contributes its p-torsion size to power k. -/
def moment (k : ℕ) : ℤ :=
  letI := Fintype.ofFinite (Subgroup A)
  ∑ H : Subgroup A, contribution p G A H k

omit [Finite G] in
theorem subgroup_term (hG : IsPGroup p G) (P : Sylow p A) (H : Subgroup A) :
    combine p d (contribution p G A H) 0 ≡
      (if H = P.toSubgroup then
        (if Nonempty (G ≃* H) then (unitFactor p d : ℤ) else 0) else 0)
      [ZMOD (base p d : ℤ)] := by
  by_cases hi : Nonempty (G ≃* H)
  · have eq : contribution p G A H = fun k => (torsion p (A ⧸ H) : ℤ)^k :=
      funext fun _ => if_pos hi
    rw [eq, combine_power, pow_zero, one_mul, if_pos hi]
    by_cases he : H = P.toSubgroup
    · have hn : ¬ p ∣ Nat.card (A ⧸ H) := by
        simpa only [he, ← Subgroup.index_eq_card] using P.not_dvd_index
      rw [if_pos he, torsion_unit p hn, Nat.cast_one, weight_unit]
    · have hd : p ∣ Nat.card (A ⧸ H) :=
        of_not_not fun hn => he (full_image p A P H (hG.of_equiv hi.some) hn)
      obtain ⟨r, hr⟩ := torsion_power p (A ⧸ H)
      have hpos : 0 < r := Nat.pos_of_ne_zero fun hz =>
        (Fact.out : p.Prime).not_dvd_one (by simpa only [hr,hz,pow_zero] using torsion_dvd p hd)
      rw [if_neg he, hr, Nat.cast_pow]
      exact weight_positive_rank p d hpos
  · have eq : contribution p G A H = fun _ => 0 := funext fun _ => if_neg hi
    rw [eq, combine_zero, if_neg hi, ite_self]

omit [Finite G] in
theorem group_residue (hG : IsPGroup p G) (P : Sylow p A) :
    combine p d (moment p G A) 0 ≡
      (if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then (unitFactor p d : ℤ) else 0)
      [ZMOD (base p d : ℤ)] := by
  let := Fintype.ofFinite (Subgroup A)
  have same : Nonempty (G ≃* P) ↔ ∃ Q : Sylow p A, Nonempty (Q ≃* G) :=
    ⟨fun h => ⟨P,⟨h.some.symm⟩⟩, fun ⟨Q,h⟩ =>
      have he := le_antisymm (Q.isPGroup'.le_sylow_of_normal P) (P.isPGroup'.le_sylow_of_normal Q)
      ⟨h.some.symm.trans (MulEquiv.subgroupCongr he)⟩⟩
  let z (H : Subgroup A) := if Nonempty (G ≃* H) then (unitFactor p d : ℤ) else 0
  have heq : (∑ H : Subgroup A, if H = P.toSubgroup then z H else 0) =
      (if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then (unitFactor p d : ℤ) else 0) :=
    (Finset.sum_ite_eq' Finset.univ P.toSubgroup z).trans
      ((if_pos (Finset.mem_univ _)).trans (if_congr same rfl rfl))
  rw [← heq]
  change combine p d (fun k => ∑ H : Subgroup A, contribution p G A H k) 0 ≡ _
    [ZMOD (base p d : ℤ)]
  rw [combine_sum p d Finset.univ (contribution p G A)]
  exact Int.ModEq.sum fun H _ => subgroup_term p d G A hG P H

def fieldMoment (a : ℤ) (k : ℕ) : ℤ :=
  if h : Squarefree a ∧ a ≠ 1 then
    letI : Fact (Squarefree a) := ⟨h.1⟩
    letI : Fact (a ≠ 1) := ⟨h.2⟩
    moment p G (ClassGroup (𝓞 (QuadraticAlgebra ℚ a 0))) k
  else 0

omit [Finite G] in
theorem field_residue (hG : IsPGroup p G) (a : ℤ) :
    combine p d (fieldMoment p G a) 0 ≡
      (if HasQuadPSylowIso p G a then (unitFactor p d : ℤ) else 0)
      [ZMOD (base p d : ℤ)] := by
  by_cases h : Squarefree a ∧ a ≠ 1
  · let : Fact (Squarefree a) := ⟨h.1⟩
    let : Fact (a ≠ 1) := ⟨h.2⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ a 0))
    have he : fieldMoment p G a = moment p G A := funext fun _ => dif_pos h
    have iffP : (∃ P : Sylow p A, Nonempty (P ≃* G)) ↔ HasQuadPSylowIso p G a :=
      ⟨fun hP => ⟨h.1,h.2,hP⟩, fun ⟨_,_,hP⟩ => hP⟩
    simpa only [he, iffP] using group_residue p d G A hG default
  · have he : fieldMoment p G a = fun _ => 0 := funext fun _ => dif_neg h
    have hn : ¬ HasQuadPSylowIso p G a := fun ⟨h₁,h₂,_⟩ => h ⟨h₁,h₂⟩
    rw [he, combine_zero, if_neg hn]

def totals (s : Finset ℤ) (k : ℕ) : ℤ :=
  ∑ a ∈ s, fieldMoment p G a k

omit [Finite G] in
theorem sample_residue (hG : IsPGroup p G) (s : Finset ℤ) :
    combine p d (totals p G s) 0 ≡
      (unitFactor p d : ℤ) * (s.filter (HasQuadPSylowIso p G)).card
      [ZMOD (base p d : ℤ)] := by
  have he : (∑ a ∈ s, if HasQuadPSylowIso p G a then (unitFactor p d : ℤ) else 0) =
      (unitFactor p d : ℤ) * (s.filter (HasQuadPSylowIso p G)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← he]
  change combine p d (fun k => ∑ a ∈ s, fieldMoment p G a k) 0 ≡ _ [ZMOD (base p d : ℤ)]
  rw [combine_sum p d s (fieldMoment p G)]
  exact Int.ModEq.sum fun a _ => field_residue p d G hG a

omit [Finite G] in
theorem recover (hG : IsPGroup p G) (s : Finset ℤ) (hs : s.card < base p d) :
    decode p d (totals p G s) = (s.filter (HasQuadPSylowIso p G)).card :=
  read_count p d _ _ (lt_of_le_of_lt (Finset.card_filter_le _ _) hs) (sample_residue p d G hG s)

omit [Finite G] in
/-- Only the first d + 1 totals are needed, including the order-zero total. -/
theorem recover_from_prefix (hG : IsPGroup p G) (s : Finset ℤ) (hs : s.card < base p d)
    (v : ℕ → ℤ) (hv : ∀ j ≤ d, v j = totals p G s j) :
    decode p d v = (s.filter (HasQuadPSylowIso p G)).card := by
  have he := uses_first p d v (totals p G s) 0 (by simpa only [zero_add] using hv)
  simpa only [decode, he] using recover p d G hG s hs

theorem enough (N : ℕ) : N < base p ((2 * Nat.log p N).sqrt + 1) := by
  have hp := (Fact.out : p.Prime)
  have hh : (Nat.log p N).succ ≤ tri ((2 * Nat.log p N).sqrt + 1) := by
    have h := tri_twice ((2 * Nat.log p N).sqrt + 1)
    have h' := Nat.lt_succ_sqrt (2 * Nat.log p N)
    nlinarith
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt N)
    (Nat.pow_le_pow_right hp.pos hh)

theorem exists_degree (N : ℕ) : ∃ i, N < base p i := ⟨_, enough p N⟩

def degree (N : ℕ) : ℕ := Nat.find (exists_degree p N)

theorem degree_le (N : ℕ) : degree p N ≤ (2 * Nat.log p N).sqrt + 1 :=
  Nat.find_min' (exists_degree p N) (enough p N)

/-- The smallest d with p to the power 1 + ... + d greater than the sample size. -/
theorem degree_min {N i : ℕ} (h : N < base p i) : degree p N ≤ i :=
  Nat.find_min' (exists_degree p N) h

def numerator (X : ℕ) : ℕ :=
  let s := imagQuadRadicandsUpTo X
  decode p (degree p s.card) (totals p G s)

omit [Finite G] in
/-- Exact finite count with the original cutoff and original class-group predicate. -/
theorem exact_numerator (hG : IsPGroup p G) (X : ℕ) :
    numerator p G X = ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card :=
  recover p _ G hG _ (Nat.find_spec (exists_degree p _))

theorem original_iff (hG : IsPGroup p G) :
    Tendsto (fun X : ℕ =>
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 G)) ↔
    Tendsto (fun X : ℕ => (numerator p G X : ℝ) / (imagQuadRadicandsUpTo X).card)
      atTop (nhds (cohenLenstraWeight p 0 G)) := by
  simp only [exact_numerator p G hG]

end
end Syxtek.TriangularMoments
