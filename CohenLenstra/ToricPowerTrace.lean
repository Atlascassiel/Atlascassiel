import CohenLenstra.ModularClassOrder
import CohenLenstra.TorsionProfiles

/-! # Exact Sylow types from the divisibility of powered character traces -/

namespace Syxtek.CohenLenstra

def traceLayer (p k z : ℕ) : Prop := p^k ∣ z ∧ ¬p^(k+1) ∣ z

theorem trace_layer_unique {p i j z : ℕ} (a : traceLayer p i z) (b : traceLayer p j z) :
    i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim (a.2 ((pow_dvd_pow p lt).trans b.1))
  · exact eq
  · exact False.elim (b.2 ((pow_dvd_pow p gt).trans a.1))

theorem trace_layer_complement {p k z w : ℕ} (h : p^(k+1) ∣ z+w) :
    traceLayer p k z ↔ traceLayer p k w := by
  have flip {n : ℕ} (both : n ∣ z+w) : n ∣ z ↔ n ∣ w := by
    constructor
    · intro hz
      exact (Nat.dvd_add_iff_right hz).mpr both
    · intro hw
      exact (Nat.dvd_add_iff_left hw).mpr both
  exact and_congr (flip ((pow_dvd_pow p (Nat.le_succ k)).trans h)) (not_congr (flip h))

theorem toric_power_trace_layer {p e a h N C W : ℕ} (hp : p.Prime) (hn : h ≠ 0)
    (he : h.factorization p = e) (ha : a ≤ e) (big : p^(2*e+1) ∣ N)
    (trace : W+h^2*p^a = N*h*C) : traceLayer p (2*e+a) W := by
  have dh : p^e ∣ h := (hp.pow_dvd_iff_le_factorization hn).2 he.ge
  have both : p^(2*e+a+1) ∣ W+h^2*p^a := by
    rw [trace]
    apply dvd_mul_of_dvd_left _ C
    refine (pow_dvd_pow p (show 2*e+a+1 ≤ (2*e+1)+e by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul big dh
  apply (trace_layer_complement both).2
  have hpow : h^2*p^a ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hp.ne_zero)
  apply (valuation_layer_modEq hp hpow (Nat.ModEq.refl _)).2
  rw [Nat.factorization_mul (pow_ne_zero _ hn) (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow,Nat.factorization_pow_self hp]
  simp [he]

private theorem torsion_power_le_card {p e : ℕ} [Fact p.Prime] (B : Type*) [CommGroup B]
    [Finite B] (hb : IsPGroup p B) (card : Nat.card B = p^e) (j : ℕ) :
    ∃ a ≤ e, torsionProfile p B j = p^a := by
  let U := (powMonoidHom (p^j) : B →* B).ker
  obtain ⟨a, ha⟩ := (hb.to_subgroup U).exists_card_eq
  refine ⟨a, ?_, ha⟩
  have bound := U.card_le_card_group
  rw [ha,card] at bound
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp bound

theorem toric_traces_iff_sylow_iso {p e N : ℕ} [Fact p.Prime]
    (A G : Type*) [CommGroup A] [Finite A] [CommGroup G] [Finite G]
    (P : Sylow p A) (hg : IsPGroup p G) (card : Nat.card G = p^e)
    (fieldOrder : (Nat.card A).factorization p = e) (big : p^(2*e+1) ∣ N)
    (W C : ℕ → ℕ)
    (trace : ∀ j, W j+(Nat.card A)^2*torsionProfile p A j = N*Nat.card A*C j) :
    Nonempty (P ≃* G) ↔ ∀ j ≤ e+1,
      traceLayer p (2*e+(torsionProfile p G j).factorization p) (W j) := by
  have hp : p.Prime := Fact.out
  have pc : Nat.card P = p^e := by rw [P.card_eq_multiplicity,fieldOrder]
  have kill (x : G) : x^(p^e) = 1 := by rw [← card]; exact pow_card_eq_one'
  rw [p_group_iso_iff_bounded_profile p e P G P.isPGroup' hg kill]
  have layer (j a : ℕ) (le : a ≤ e) (pow : torsionProfile p P j = p^a) :
      traceLayer p (2*e+a) (W j) := by
    apply toric_power_trace_layer hp Nat.card_pos.ne' fieldOrder le big
    simpa only [torsion_profile_sylow p A P j,pow] using trace j
  constructor
  · intro equiv j hj
    obtain ⟨a, le, pow⟩ := torsion_power_le_card P P.isPGroup' pc j
    rw [← equiv j hj,pow,Nat.factorization_pow_self hp]
    exact layer j a le pow
  · intro tests j hj
    obtain ⟨a, le, pa⟩ := torsion_power_le_card P P.isPGroup' pc j
    obtain ⟨b, _, pb⟩ := torsion_power_le_card G hg card j
    have test := tests j hj
    rw [pb,Nat.factorization_pow_self hp] at test
    have eq := trace_layer_unique (layer j a le pa) test
    rw [pa,pb,show a=b by omega]

theorem toric_ordinary_trace_order {p e h N : ℕ} (hp : p.Prime) (hh : h ≠ 0)
    (level : 1 < N) (pn : p ∣ N) :
    traceLayer p (2*e) ((N-1)*h^2) ↔ h.factorization p = e := by
  have nn : N-1 ≠ 0 := by omega
  have cop : ¬p ∣ N-1 := by
    intro div
    have both : p ∣ N-1+1 := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right div).mpr both)
  have nz := mul_ne_zero nn (pow_ne_zero 2 hh)
  change (p^(2*e) ∣ (N-1)*h^2 ∧ ¬p^(2*e+1) ∣ (N-1)*h^2) ↔ _
  rw [hp.pow_dvd_iff_le_factorization nz,hp.pow_dvd_iff_le_factorization nz,
    Nat.factorization_mul nn (pow_ne_zero 2 hh),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd cop,Nat.factorization_pow]
  simp only [Finsupp.smul_apply,smul_eq_mul,zero_add]
  omega

theorem toric_trace_classifies_target {p e N : ℕ} [Fact p.Prime]
    (A G : Type*) [CommGroup A] [Finite A] [CommGroup G] [Finite G]
    (P : Sylow p A) (hg : IsPGroup p G) (card : Nat.card G = p^e)
    (level : 1 < N) (big : p^(2*e+1) ∣ N) (W C : ℕ → ℕ)
    (ordinary : W 0 = (N-1)*(Nat.card A)^2)
    (trace : ∀ j, W j+(Nat.card A)^2*torsionProfile p A j = N*Nat.card A*C j) :
    Nonempty (P ≃* G) ↔ traceLayer p (2*e) (W 0) ∧ ∀ j ≤ e+1,
      traceLayer p (2*e+(torsionProfile p G j).factorization p) (W j) := by
  have hp : p.Prime := Fact.out
  have pn : p ∣ N := (dvd_pow_self p (by omega : 2*e+1 ≠ 0)).trans big
  rw [ordinary,toric_ordinary_trace_order hp Nat.card_pos.ne' level pn]
  constructor
  · rintro ⟨equiv⟩
    have sizes := Nat.card_congr equiv.toEquiv
    rw [P.card_eq_multiplicity,card] at sizes
    have ok := congrArg (fun z : ℕ => z.factorization p) sizes
    simp only [Nat.factorization_pow_self hp] at ok
    exact ⟨ok,(toric_traces_iff_sylow_iso A G P hg card ok big W C trace).mp ⟨equiv⟩⟩
  · rintro ⟨ok,tests⟩
    exact (toric_traces_iff_sylow_iso A G P hg card ok big W C trace).mpr tests

end Syxtek.CohenLenstra
