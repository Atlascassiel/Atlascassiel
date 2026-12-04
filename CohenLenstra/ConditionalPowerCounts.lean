import QuadraticPowerNormProfiles
import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1

/-! The single power count that selects the conditioning sample of the registered shape law. -/

namespace CohenLenstraWork.ConditionalPowerCounts

open CohenLenstraHeuristics SmallIdealClassEquality QuadraticPowerNormProfiles Syxtek.CohenLenstra Filter
open scoped NumberField Classical Topology

/-- A p-group has order p^r exactly when its (r+1)-st kernel has p^r elements. -/
theorem pgroup_order_iff_one_layer (P : Type*) [CommGroup P] [Finite P]
    (p r : ℕ) (hp : IsPGroup p P) :
    Nat.card P = p^r ↔ Nat.card (powMonoidHom (p^(r+1)) : P →* P).ker = p^r := by
  let L := (powMonoidHom (p^(r+1)) : P →* P).ker
  have full (h : ∀ x : P, x^(p^(r+1)) = 1) : Nat.card L = Nat.card P := by
    have top : L = ⊤ := top_unique fun x _ => h x
    rw [top,Subgroup.card_top]
  change _ ↔ Nat.card L = p^r
  constructor
  · intro hc
    apply (full ?_).trans hc
    intro x
    have hx : x^(Nat.card P) = 1 := pow_card_eq_one'
    rw [pow_succ,pow_mul,← hc,hx,one_pow]
  · intro hl
    have reduce (x : P) (hx : x^(p^(r+1)) = 1) : x^(p^r) = 1 := by
      let y : L := ⟨x,hx⟩
      have hy : y^(Nat.card L) = 1 := pow_card_eq_one'
      rw [hl] at hy
      exact congrArg Subtype.val hy
    have descend (n : ℕ) (x : P) (hx : x^(p^(r+n)) = 1) : x^(p^r) = 1 := by
      induction n generalizing x with
      | zero => simpa using hx
      | succ n ih =>
        apply reduce
        rw [pow_succ',pow_mul]
        apply ih (x^p)
        simpa only [← pow_mul,← pow_succ',Nat.add_succ] using hx
    have all (x : P) : x^(p^(r+1)) = 1 := by
      obtain ⟨n,hn⟩ := hp x
      have h : x^(p^(r+n)) = 1 := by rw [Nat.add_comm,pow_add,pow_mul,hn,one_pow]
      rw [pow_succ,pow_mul,descend n x h,one_pow]
    exact (full all).symm.trans hl

/-- One layer of any finite abelian group detects the exact order of its Sylow subgroup. -/
theorem exact_order_iff_one_layer (A : Type*) [CommGroup A] [Finite A]
    (p r : ℕ) [Fact p.Prime] :
    (Nat.card A).factorization p = r ↔ torsionProfile p A (r+1) = p^r := by
  let P : Sylow p A := default
  rw [torsion_profile_sylow p A P (r+1)]
  change _ ↔ Nat.card (powMonoidHom (p^(r+1)) : P →* P).ker = p^r
  rw [← pgroup_order_iff_one_layer P p r P.isPGroup',P.card_eq_multiplicity]
  constructor
  · exact congrArg (p ^ ·)
  · intro he
    have val := congrArg (fun m : ℕ => m.factorization p) he
    simpa only [Nat.factorization_pow_self (Fact.out : p.Prime)] using val

def integerOrderMatch (p r : ℕ) (d : ℤ) : Prop :=
  ∃ (hd : d < 0) (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    arithmeticPowerCount hd (p^(r+1)) = p^r

abbrev fieldOrderMatch (p r : ℕ) (d : ℤ) : Prop :=
  ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r

theorem integer_order_iff (p r : ℕ) [Fact p.Prime] {d : ℤ} (hd : d < 0) :
    integerOrderMatch p r d ↔ fieldOrderMatch p r d := by
  constructor
  · rintro ⟨_,hs,hn,h⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    refine ⟨hs,hn,(exact_order_iff_one_layer _ p r).mpr ?_⟩
    exact (arithmetic_power_count_eq hd _).symm.trans h
  · rintro ⟨hs,hn,h⟩
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    exact ⟨hd,hs,hn,(arithmetic_power_count_eq hd _).trans ((exact_order_iff_one_layer _ p r).mp h)⟩

noncomputable def conditionalIntegerFrequency (p : ℕ) (G : Type*) [CommGroup G] (X : ℕ) : ℝ :=
  let r := (Nat.card G).factorization p
  (((imagQuadRadicandsUpTo X).filter (integerLayersMatch p r G)).card : ℝ) /
    ((imagQuadRadicandsUpTo X).filter (integerOrderMatch p r)).card

theorem conditional_frequency_eq (p : ℕ) [Fact p.Prime] (G : Type*) [CommGroup G] [Finite G]
    (hg : IsPGroup p G) (X : ℕ) :
    conditionalIntegerFrequency p G X =
      (((imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        ((imagQuadRadicandsUpTo X).filter (fieldOrderMatch p ((Nat.card G).factorization p))).card := by
  let r := (Nat.card G).factorization p
  have kill (x : G) : x^(p^r) = 1 := by
    obtain ⟨k,hk⟩ := hg.exists_card_eq
    dsimp [r]
    rw [hk,Nat.factorization_pow_self (Fact.out : p.Prime),← hk]
    exact pow_card_eq_one'
  have neg {d : ℤ} (h : d ∈ imagQuadRadicandsUpTo X) : d < 0 := by
    have le := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    omega
  have num : (imagQuadRadicandsUpTo X).filter (integerLayersMatch p r G) =
      (imagQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G) :=
    Finset.filter_congr fun _ h => integer_layers_iff_sylow p r G hg kill (neg h)
  have den : (imagQuadRadicandsUpTo X).filter (integerOrderMatch p r) =
      (imagQuadRadicandsUpTo X).filter (fieldOrderMatch p r) :=
    Finset.filter_congr fun _ h => integer_order_iff p r (neg h)
  change (((imagQuadRadicandsUpTo X).filter (integerLayersMatch p r G)).card : ℝ) /
    ((imagQuadRadicandsUpTo X).filter (integerOrderMatch p r)).card = _
  rw [num,den]

def ConditionalIntegerLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type) [CommGroup G] [Fintype G],
    IsPGroup p G → Nat.card G ≠ 1 → Nat.card G ≠ p →
    let r := (Nat.card G).factorization p
    let scale : ℝ := ∏ i ∈ Finset.range r, ((p : ℝ)-((p : ℝ)⁻¹)^i)
    Tendsto (conditionalIntegerFrequency p G) atTop (𝓝 (scale / Nat.card (G ≃* G)))

theorem registered_shape_iff_conditional_integer_laws :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.H2 ↔
      ConditionalIntegerLaws := by
  constructor <;> intro h p _ hp G _ _ hg h1 hpCard
  · apply (h p hp G hg h1 hpCard).congr'
    apply Filter.Eventually.of_forall
    intro X
    rw [conditional_frequency_eq p G hg]
  · apply (h p hp G hg h1 hpCard).congr'
    apply Filter.Eventually.of_forall
    intro X
    rw [conditional_frequency_eq p G hg]


noncomputable def integerOrderFrequency (p r X : ℕ) : ℝ :=
  (((imagQuadRadicandsUpTo X).filter (integerOrderMatch p r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card

theorem marginal_frequency_eq (p r : ℕ) [Fact p.Prime] (X : ℕ) :
    integerOrderFrequency p r X =
      (((imagQuadRadicandsUpTo X).filter (fieldOrderMatch p r)).card : ℝ) / (imagQuadRadicandsUpTo X).card := by
  have eq : (imagQuadRadicandsUpTo X).filter (integerOrderMatch p r) =
      (imagQuadRadicandsUpTo X).filter (fieldOrderMatch p r) := by
    apply Finset.filter_congr
    intro d h
    have le := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    exact integer_order_iff p r (by omega)
  simp only [integerOrderFrequency,eq]

def MarginalIntegerLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r : ℕ,
    let scale : ℝ := ∏ i ∈ Finset.range r, ((p : ℝ)-((p : ℝ)⁻¹)^i)
    Tendsto (integerOrderFrequency p r) atTop (𝓝 (cohenLenstraWeight p 0 Unit / scale))

theorem registered_order_iff_marginal_integer_laws :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.H1 ↔
      MarginalIntegerLaws := by
  constructor <;> intro h p _ hp r
  · apply (h p hp r).congr'
    apply Filter.Eventually.of_forall
    intro X
    rw [marginal_frequency_eq]
  · apply (h p hp r).congr'
    apply Filter.Eventually.of_forall
    intro X
    rw [marginal_frequency_eq]

end CohenLenstraWork.ConditionalPowerCounts
