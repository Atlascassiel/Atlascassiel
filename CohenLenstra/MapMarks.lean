import FormalConjectures.Wikipedia.CohenLenstraHeuristics

/-! One residue for the full imaginary quadratic Sylow numerator.

For fixed p and G, count all maps and choices satisfying the equations below.
The same map is shared by all b pairs. Theorem residue_total sums first, then
no_wrap reads the exact number of matching fields. Theorem original_iff
leaves the limiting average open. No conjecture is used in these proofs. -/
namespace Syxtek.MapMarks

open CohenLenstraHeuristics Filter NumberField
open scoped Classical NumberField

noncomputable section

variable (p b : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
  (A : Type*) [CommGroup A] [Finite A]

def depth : ℕ := (Nat.card (G ≃* G)).factorization p + b

def roots (A : Type*) [CommGroup A] : ℕ :=
  Nat.card (powMonoidHom p : A →* A).ker

local instance homFinite : Finite (G →* A) :=
  Finite.of_injective (fun f : G →* A => ⇑f) DFunLike.coe_injective

local instance isoFinite : Finite (G ≃* A) :=
  Finite.of_injective (fun f : G ≃* A => ⇑f) DFunLike.coe_injective

def marks : ℕ :=
  letI := Fintype.ofFinite (G →* A)
  ∑ f : G →* A, Nat.card f.ker ^ depth p b G * roots p (A ⧸ f.range) ^ b

/-- Auxiliary subgroup count used only in the proof. -/
def hits : ℕ :=
  letI := Fintype.ofFinite (Subgroup A)
  ∑ H : Subgroup A, if Nonempty (G ≃* H) then roots p (A ⧸ H) ^ b else 0

variable {A G} in
theorem torsion_dvd (h : p ∣ Nat.card A) : p ∣ roots p A :=
  let ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := A) p h
  let z : (powMonoidHom p : A →* A).ker := ⟨g, show g ^ p = 1 from hg ▸ pow_orderOf_eq_one g⟩
  have hz : orderOf z = p := (Subgroup.orderOf_coe z).symm.trans hg
  dvd_trans (dvd_of_eq hz.symm) (orderOf_dvd_natCard z)

variable {A G} in
omit [Finite A] in
theorem torsion_unit (h : ¬ p ∣ Nat.card A) : roots p A = 1 :=
  Subgroup.card_eq_one.mpr
    (le_bot_iff.mp fun x hx =>
      let hd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (show x ^ p = 1 from hx)
      (Nat.dvd_prime (Fact.out : p.Prime) |>.mp hd).elim
        (fun h1 => orderOf_eq_one_iff.mp h1)
        (fun h2 => False.elim (h (h2 ▸ orderOf_dvd_natCard x))))

omit [Finite G] [Finite A] in
def embed (H : Subgroup A) (e : G ≃* H) : G →* A :=
  H.subtype.comp e.toMonoidHom

omit [Finite G] [Finite A] in
theorem embed_range (H : Subgroup A) (e : G ≃* H) : (embed G A H e).range = H :=
  Subgroup.ext fun x =>
    ⟨fun ⟨y,hy⟩ => hy ▸ (e y).property,
     fun hx => ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩⟩

omit [Finite G] [Finite A] in
def imageEquiv (H : Subgroup A) :
    (G ≃* H) ≃ {f : G →* A // Function.Injective f ∧ f.range = H} :=
  let forward := fun e : G ≃* H =>
    (⟨embed G A H e, H.subtype_injective.comp e.injective, embed_range G A H e⟩ :
      {f : G →* A // Function.Injective f ∧ f.range = H})
  Equiv.ofBijective forward
    ⟨fun _ _ he => MulEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun (congrArg Subtype.val he) x),
     fun ⟨f,hf,hr⟩ =>
       let g := f.codRestrict H fun x => hr ▸ (show f x ∈ f.range from ⟨x,rfl⟩)
       have hg : Function.Bijective g :=
         ⟨fun _ _ h => hf (congrArg Subtype.val h),
          fun y =>
            have hy : y.val ∈ f.range := hr.symm ▸ y.property
            let ⟨x,hx⟩ := hy
            ⟨x,Subtype.ext hx⟩⟩
       ⟨MulEquiv.ofBijective g hg, Subtype.ext (MonoidHom.ext fun _ => rfl)⟩⟩

omit [Finite G] [Finite A] in
def autEquiv (H : Subgroup A) (e : G ≃* H) : (G ≃* H) ≃ (G ≃* G) where
  toFun u := u.trans e.symm
  invFun v := v.trans e
  left_inv u := MulEquiv.ext fun x => e.apply_symm_apply (u x)
  right_inv v := MulEquiv.ext fun x => e.symm_apply_apply (v x)

omit [Finite G] [Finite A] in
theorem iso_count (H : Subgroup A) : Nat.card (G ≃* H) =
    if Nonempty (G ≃* H) then Nat.card (G ≃* G) else 0 :=
  if h : Nonempty (G ≃* H) then
    (Nat.card_congr (autEquiv G A H h.some)).trans (if_pos h).symm
  else
    (Nat.card_eq_zero.mpr (.inl (not_nonempty_iff.mp h))).trans (if_neg h).symm

omit [Fact p.Prime] [Finite G] [Finite A] in
theorem count_fiber [Fintype (G →* A)] (H : Subgroup A) :
    (∑ f : G →* A with f.range = H,
      if Function.Injective f then roots p (A ⧸ f.range) ^ b else 0) =
    Nat.card (G ≃* G) * (if Nonempty (G ≃* H) then roots p (A ⧸ H) ^ b else 0) :=
  let S := (Finset.univ : Finset (G →* A)).filter (fun f : G →* A => Function.Injective f ∧ f.range = H)
  have hS : S.card = Nat.card (G ≃* H) :=
    calc
      _ = Fintype.card {f : G →* A // Function.Injective f ∧ f.range = H} :=
        (Fintype.card_subtype _).symm
      _ = _ := Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (imageEquiv G A H).symm)
  calc
    _ = ∑ f ∈ S, roots p (A ⧸ f.range) ^ b := by
      simp only [S, Finset.sum_filter, ← ite_and, and_comm]
    _ = S.card * roots p (A ⧸ H) ^ b :=
      Finset.sum_const_nat fun f hf =>
        congrArg (fun J : Subgroup A => roots p (A ⧸ J) ^ b) (Finset.mem_filter.mp hf).2.2
    _ = _ := by simp only [hS, iso_count G A H, ite_mul, mul_ite, zero_mul, mul_zero]

omit [Finite G] [Finite A] in
theorem one_map (hG : IsPGroup p G) (f : G →* A) :
    Nat.card f.ker ^ depth p b G * roots p (A ⧸ f.range) ^ b ≡
      (if Function.Injective f then roots p (A ⧸ f.range) ^ b else 0) [MOD p ^ depth p b G] :=
  (hG.to_subgroup f.ker).card_eq_or_dvd.elim
    (fun h =>
      have hi := f.ker_eq_bot_iff.mp (Subgroup.card_eq_one.mp h)
      by simp only [h, one_pow, one_mul, if_pos hi, Nat.ModEq.refl])
    (fun hd =>
      have hn : ¬Function.Injective f := fun h =>
        (Fact.out : p.Prime).not_dvd_one ((Subgroup.card_eq_one.mpr (f.ker_eq_bot_iff.mpr h)) ▸ hd)
      (if_neg hn : (if Function.Injective f then roots p (A ⧸ f.range) ^ b else 0) = 0).symm ▸
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _))

theorem map_count (hG : IsPGroup p G) :
    marks p b G A ≡ Nat.card (G ≃* G) * hits p b G A [MOD p ^ depth p b G] :=
  letI := Fintype.ofFinite (G →* A)
  letI := Fintype.ofFinite (Subgroup A)
  let w (f : G →* A) := if Function.Injective f then roots p (A ⧸ f.range) ^ b else 0
  have collapse : (∑ f : G →* A, w f) = Nat.card (G ≃* G) * hits p b G A :=
    calc
      _ = ∑ H : Subgroup A, ∑ f : G →* A with f.range = H, w f :=
        (Finset.sum_fiberwise Finset.univ (fun f : G →* A => f.range) w).symm
      _ = ∑ H : Subgroup A, Nat.card (G ≃* G) *
          (if Nonempty (G ≃* H) then roots p (A ⧸ H) ^ b else 0) :=
        Finset.sum_congr rfl fun H _ => count_fiber p b G A H
      _ = _ := (Finset.mul_sum _ _ _).symm
  collapse ▸ (show marks p b G A ≡ ∑ f : G →* A, w f [MOD p ^ depth p b G] from
    Nat.ModEq.sum fun f _ => one_map p b G A hG f)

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

omit [Finite G] in
theorem image_residue (hG : IsPGroup p G) (P : Sylow p A) (H : Subgroup A) :
    (if Nonempty (G ≃* H) then roots p (A ⧸ H) ^ b else 0) ≡
    (if H = P.toSubgroup then (if Nonempty (G ≃* H) then 1 else 0) else 0) [MOD p ^ b] :=
  if he : H = P.toSubgroup then
    have hn : ¬ p ∣ Nat.card (A ⧸ H) := by
      simpa only [he, ← Subgroup.index_eq_card] using P.not_dvd_index
    by simp only [if_pos he, torsion_unit p hn, one_pow, Nat.ModEq.refl]
  else
    if hi : Nonempty (G ≃* H) then
      have hd : p ∣ Nat.card (A ⧸ H) :=
        of_not_not fun hn => he (full_image p A P H (hG.of_equiv hi.some) hn)
      by simpa only [if_pos hi, if_neg he] using
        (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (torsion_dvd p hd) b))
    else
      by simp only [if_neg hi, if_neg he, Nat.ModEq.refl]

omit [Finite G] in
theorem image_test (hG : IsPGroup p G) (P : Sylow p A) :
    hits p b G A ≡ (if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then 1 else 0) [MOD p ^ b] :=
  letI := Fintype.ofFinite (Subgroup A)
  have same : Nonempty (G ≃* P) ↔ ∃ Q : Sylow p A, Nonempty (Q ≃* G) :=
    ⟨fun h => ⟨P,⟨h.some.symm⟩⟩, fun ⟨Q,h⟩ =>
      have he := le_antisymm (Q.isPGroup'.le_sylow_of_normal P) (P.isPGroup'.le_sylow_of_normal Q)
      ⟨h.some.symm.trans (MulEquiv.subgroupCongr he)⟩⟩
  let z (H : Subgroup A) := if Nonempty (G ≃* H) then 1 else 0
  have heq : (∑ H : Subgroup A, if H = P.toSubgroup then z H else 0) =
      (if ∃ Q : Sylow p A, Nonempty (Q ≃* G) then 1 else 0) :=
    (Finset.sum_ite_eq' Finset.univ P.toSubgroup z).trans
      ((if_pos (Finset.mem_univ _)).trans (if_congr same rfl rfl))
  heq ▸ (show hits p b G A ≡ ∑ H : Subgroup A, if H = P.toSubgroup then z H else 0 [MOD p ^ b] from
    Nat.ModEq.sum fun H _ => image_residue p b G A hG P H)

/-- Equation pairs, without any quotient in the definition. -/
abbrev Pairs (f : G →* A) := {z : A × G // f z.2 = z.1^p}

abbrev Eligible (f : G →* A) := {a : A // a^p ∈ f.range}

def pairEquiv (f : G →* A) :
    Pairs p G A f ≃ Eligible p G A f × f.ker :=
  let c : Eligible p G A f → G := fun a => Classical.choose a.property
  have hc (a : Eligible p G A f) : f (c a) = a.val ^ p := Classical.choose_spec a.property
  let base (z : Pairs p G A f) : Eligible p G A f :=
    ⟨z.val.1, z.val.2, z.property⟩
  let fw (z : Pairs p G A f) : Eligible p G A f × f.ker :=
    (base z, ⟨z.val.2 / c (base z), show f (z.val.2 / c (base z)) = 1 from
      (map_div f _ _).trans (div_eq_one.mpr (z.property.trans (hc (base z)).symm))⟩)
  let bw (w : Eligible p G A f × f.ker) : Pairs p G A f :=
    ⟨(w.1.val, w.2.val * c w.1), (map_mul f _ _).trans
      ((congrArg (· * f (c w.1)) (show f w.2.val = 1 from w.2.property)).trans
        ((one_mul _).trans (hc w.1)))⟩
  ⟨fw,bw,fun _ => Subtype.ext (Prod.ext rfl (div_mul_cancel _ _)),
    fun _ => Prod.ext rfl (Subtype.ext (mul_div_cancel_right _ _))⟩

def liftEquiv (f : G →* A) :
    Eligible p G A f ≃ (powMonoidHom p : (A ⧸ f.range) →* (A ⧸ f.range)).ker × f.range :=
  let π := QuotientGroup.mk' f.range
  let T := (powMonoidHom p : (A ⧸ f.range) →* (A ⧸ f.range)).ker
  let c (t : T) : A := Function.surjInv (QuotientGroup.mk'_surjective f.range) t.val
  have hc (t : T) : π (c t) = t.val :=
    Function.surjInv_eq (QuotientGroup.mk'_surjective f.range) t.val
  let base (a : Eligible p G A f) : T :=
    ⟨π a.val, show π a.val ^ p = 1 from
      (map_pow π _ _).symm.trans ((QuotientGroup.eq_one_iff _).mpr a.property)⟩
  let fw (a : Eligible p G A f) : T × f.range :=
    (base a, ⟨a.val / c (base a), (QuotientGroup.eq_one_iff _).mp
      ((map_div π _ _).trans (div_eq_one.mpr (hc (base a)).symm))⟩)
  have val (w : T × f.range) : π (w.2.val * c w.1) = w.1.val :=
    (map_mul π _ _).trans ((congrArg (· * π (c w.1))
      (show π w.2.val = 1 from (QuotientGroup.eq_one_iff _).mpr w.2.property)).trans
        ((one_mul _).trans (hc w.1)))
  let bw (w : T × f.range) : Eligible p G A f :=
    ⟨w.2.val * c w.1, (QuotientGroup.eq_one_iff _).mp ((map_pow π _ _).trans
      ((congrArg (· ^ p) (val w)).trans (show w.1.val ^ p = 1 from w.1.property)))⟩
  have first (w : T × f.range) : base (bw w) = w.1 := Subtype.ext (val w)
  ⟨fw,bw,fun _ => Subtype.ext (div_mul_cancel _ _), fun w =>
    Prod.ext (first w) (Subtype.ext
      ((congrArg (fun t => (bw w).val / c t) (first w)).trans (mul_div_cancel_right _ _)))⟩

omit [Fact p.Prime] [Finite G] [Finite A] in
theorem pair_count (f : G →* A) :
    Nat.card (Pairs p G A f) = Nat.card G * roots p (A ⧸ f.range) :=
  have hi : Nat.card G = Nat.card f.range * Nat.card f.ker :=
    f.ker.card_eq_card_quotient_mul_card_subgroup.trans
      (congrArg (· * Nat.card f.ker) (Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv))
  have he : Nat.card (Eligible p G A f) = roots p (A ⧸ f.range) * Nat.card f.range :=
    (Nat.card_congr (liftEquiv p G A f)).trans (Nat.card_prod _ _)
  calc
    _ = Nat.card (Eligible p G A f) * Nat.card f.ker :=
      (Nat.card_congr (pairEquiv p G A f)).trans (Nat.card_prod _ _)
    _ = _ := by rw [he, mul_assoc, ← hi, mul_comm]

/-- Count solutions (f, z, x, y) with f(z_i)=1 and b separate equations x_j^p=f(y_j). -/
def equations : ℕ :=
  letI := Fintype.ofFinite (G →* A)
  ∑ f : G →* A, Nat.card ((Fin (depth p b G) → f.ker) × (Fin b → Pairs p G A f))

omit [Fact p.Prime] in
theorem equations_count : equations p b G A = Nat.card G ^ b * marks p b G A :=
  letI := Fintype.ofFinite (G →* A)
  calc
    _ = ∑ f : G →* A, Nat.card G ^ b * (Nat.card f.ker ^ depth p b G * roots p (A ⧸ f.range) ^ b) :=
      Finset.sum_congr rfl fun f _ => by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin,
          pair_count, mul_pow, mul_left_comm]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Keep b base-p digits after accounting for the fixed automorphism factor. -/
def modulus : ℕ := Nat.card G ^ b * p ^ depth p b G

def scale : ℕ := Nat.card G ^ b * Nat.card (G ≃* G)

omit [Fact p.Prime] in
theorem scale_pos : 0 < scale b G :=
  Nat.mul_pos (pow_pos Nat.card_pos _) Nat.card_pos

/-- Account for repeated isomorphisms at the same image. -/
theorem equation_residue (hG : IsPGroup p G) :
    equations p b G A ≡
      (if ∃ P : Sylow p A, Nonempty (P ≃* G) then scale b G else 0) [MOD modulus p b G] :=
  let u := Nat.card (G ≃* G)
  have hm : p ^ depth p b G ∣ u * p^b :=
    dvd_trans (dvd_of_eq (pow_add p _ _)) (Nat.mul_dvd_mul_right (Nat.ordProj_dvd u p) (p^b))
  have h : marks p b G A ≡
      u * (if ∃ P : Sylow p A, Nonempty (P ≃* G) then 1 else 0) [MOD p ^ depth p b G] :=
    (map_count p b G A hG).trans (((image_test p b G A hG default).mul_left' u).of_dvd hm)
  have he : equations p b G A ≡
      Nat.card G ^ b * (u * (if ∃ P : Sylow p A, Nonempty (P ≃* G) then 1 else 0))
      [MOD modulus p b G] :=
    (congrArg (· % modulus p b G) (equations_count p b G A)).trans (h.mul_left' (Nat.card G ^ b))
  by simpa only [mul_ite, mul_one, mul_zero, scale, u] using he

def fieldEquations (d : ℤ) : ℕ :=
  if h : Squarefree d ∧ d ≠ 1 then
    letI : Fact (Squarefree d) := ⟨h.1⟩
    letI : Fact (d ≠ 1) := ⟨h.2⟩
    equations p b G (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))
  else 0

theorem field_residue (hG : IsPGroup p G) (d : ℤ) :
    fieldEquations p b G d ≡
      (if HasQuadPSylowIso p G d then scale b G else 0) [MOD modulus p b G] :=
  if h : Squarefree d ∧ d ≠ 1 then
    letI : Fact (Squarefree d) := ⟨h.1⟩
    letI : Fact (d ≠ 1) := ⟨h.2⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    have he : fieldEquations p b G d = equations p b G A := dif_pos h
    have iffP : (∃ P : Sylow p A, Nonempty (P ≃* G)) ↔ HasQuadPSylowIso p G d :=
      ⟨fun hP => ⟨h.1,h.2,hP⟩, fun ⟨_,_,hP⟩ => hP⟩
    by simpa only [he, iffP] using equation_residue p b G A hG
  else
    have he : fieldEquations p b G d = 0 := dif_neg h
    have hn : ¬ HasQuadPSylowIso p G d := fun ⟨h₁,h₂,_⟩ => h ⟨h₁,h₂⟩
    by simp only [he, if_neg hn, Nat.ModEq.refl]

theorem residue_total (hG : IsPGroup p G) (s : Finset ℤ) :
    (∑ d ∈ s, fieldEquations p b G d) ≡
      (s.filter (HasQuadPSylowIso p G)).card * scale b G [MOD modulus p b G] :=
  have hw : (∑ d ∈ s, if HasQuadPSylowIso p G d then scale b G else 0) =
      (s.filter (HasQuadPSylowIso p G)).card * scale b G :=
    (Finset.sum_filter (HasQuadPSylowIso p G) (fun _ => scale b G)).symm.trans
      (Finset.sum_const_nat fun _ _ => rfl)
  hw ▸ (Nat.ModEq.sum (s := s) fun d _ => field_residue p b G hG d)

theorem no_wrap (hG : IsPGroup p G) (s : Finset ℤ)
    (h : s.card * Nat.card (G ≃* G) < p ^ depth p b G) :
    (∑ d ∈ s, fieldEquations p b G d) % modulus p b G =
      (s.filter (HasQuadPSylowIso p G)).card * scale b G :=
  let n := (s.filter (HasQuadPSylowIso p G)).card
  have hn : n * Nat.card (G ≃* G) < p ^ depth p b G :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_filter_le s _)) h
  have hs : n * scale b G < modulus p b G :=
    (mul_left_comm n (Nat.card G ^ b) (Nat.card (G ≃* G))).symm ▸
      Nat.mul_lt_mul_of_pos_left hn (pow_pos Nat.card_pos b)
  Eq.trans (residue_total p b G hG s) (Nat.mod_eq_of_lt hs)

/-- A sufficient number of digits, including at an empty cutoff. -/
def digits (N : ℕ) : ℕ :=
  Nat.log p (N * Nat.card (G ≃* G) / p ^ (Nat.card (G ≃* G)).factorization p) + 1

omit [Finite G] in
theorem enough_digits (N : ℕ) :
    N * Nat.card (G ≃* G) < p ^ depth p (digits p G N) G :=
  let u := Nat.card (G ≃* G)
  let m := p ^ u.factorization p
  have hm : 0 < m := pow_pos (Fact.out : p.Prime).pos _
  have h : N*u < p ^ digits p G N * m :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _)
  (show p ^ digits p G N * m = p ^ depth p (digits p G N) G from
    (mul_comm _ _).trans (pow_add p _ _).symm) ▸ h

def numerator (X : ℕ) : ℕ :=
  let s := imagQuadRadicandsUpTo X
  let j := digits p G s.card
  ((∑ d ∈ s, fieldEquations p j G d) % modulus p j G) / scale j G

/-- One remainder after summing the entire sample, for every cutoff. -/
theorem exact_numerator (hG : IsPGroup p G) (X : ℕ) :
    numerator p G X = ((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card :=
  let s := imagQuadRadicandsUpTo X
  let j := digits p G s.card
  (congrArg (· / scale j G) (no_wrap p j G hG s (enough_digits p G s.card))).trans
    (Nat.mul_div_cancel _ (scale_pos j G))

theorem original_iff (hG : IsPGroup p G) :
    Tendsto (fun X : ℕ =>
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        (imagQuadRadicandsUpTo X).card) atTop (nhds (cohenLenstraWeight p 0 G)) ↔
    Tendsto (fun X : ℕ => (numerator p G X : ℝ) / (imagQuadRadicandsUpTo X).card)
      atTop (nhds (cohenLenstraWeight p 0 G)) := by
  simp only [exact_numerator p G hG]

end
end Syxtek.MapMarks
