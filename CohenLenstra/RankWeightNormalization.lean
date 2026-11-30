import CohenLenstra.SparseRankTests
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # Normalization of the first-rank weights by a Durfee-rectangle identity -/

namespace Syxtek.CohenLenstra

open Filter CohenLenstraHeuristics
open scoped BigOperators Topology

private noncomputable def etaRect (q : ℝ) (r : ℕ) := ∏ j ∈ Finset.range r, (1-q^(j+1))

private lemma etaRect_succ (q : ℝ) (n : ℕ) :
    etaRect q (n+1) = etaRect q n * (1-q^(n+1)) := Finset.prod_range_succ _ n

private lemma etaRect_bounds {q : ℝ} (hq : 0 < q) (hq3 : q ≤ 1/3) (n : ℕ) :
    1/2 + (1/2 : ℝ)*(1/3 : ℝ)^n ≤ etaRect q n ∧ etaRect q n ≤ 1 := by
  induction n with
  | zero => norm_num [etaRect]
  | succ n ih =>
    have nonneg : 0 ≤ etaRect q n := by
      have : 0 ≤ (1/3:ℝ)^n := by positivity
      linarith [ih.1]
    have loss : etaRect q n * q^(n+1) ≤ (1/3:ℝ)^(n+1) :=
      (mul_le_of_le_one_left (pow_nonneg hq.le _) ih.2).trans
        (pow_le_pow_left₀ hq.le hq3 _)
    rw [etaRect_succ]
    constructor
    · rw [pow_succ (1/3:ℝ) n] at loss ⊢
      linarith [ih.1]
    · exact (mul_le_of_le_one_right nonneg (by linarith [pow_nonneg hq.le (n+1)])).trans ih.2

noncomputable def rectangleTerm (q : ℝ) (m r : ℕ) : ℝ :=
  q^(r*(r+m)) / (etaRect q r * etaRect q (r+m))

/-- The classical Durfee-rectangle sum in the range needed for odd primes. -/
theorem durfee_rectangle_mass {q : ℝ} (hq : 0 < q) (hq3 : q ≤ 1/3) (m : ℕ) :
    (∑' r, rectangleTerm q m r) = 1 / (∏' j : ℕ, (1-q^(j+1))) := by
  let c := ∏' j : ℕ, (1-q^(j+1))
  have qlt : q < 1 := by linarith
  have etaLow (r : ℕ) : (1/2:ℝ) ≤ etaRect q r := by
    have h := (etaRect_bounds hq hq3 r).1
    have : 0 ≤ (1/3:ℝ)^r := by positivity
    linarith
  have etaPos (r : ℕ) : 0 < etaRect q r := lt_of_lt_of_le (by norm_num) (etaLow r)
  have fpos (r : ℕ) : 0 < 1-q^(r+1) := sub_pos.mpr (pow_lt_one₀ hq.le qlt (by omega))
  have gsum := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le qlt)
  have multi : Multipliable (fun j : ℕ => 1-q^(j+1)) := by
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable gsum.neg
  have etaLim : Tendsto (etaRect q) atTop (𝓝 c) := multi.hasProd.tendsto_prod_nat
  have cPos : 0 < c := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ge_of_tendsto' etaLim etaLow)
  let major (r : ℕ) := 4 * (1/3:ℝ)^r
  have smajor : Summable major :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).mul_left 4
  have bound (a r : ℕ) : ‖rectangleTerm q a r‖ ≤ major r := by
    have hden : (1/4:ℝ) ≤ etaRect q r * etaRect q (r+a) := by
      have h := mul_le_mul (etaLow r) (etaLow (r+a)) (by norm_num) (etaPos r).le
      linarith
    have exponent : r ≤ r*(r+a) := by nlinarith [Nat.le_mul_self r]
    have num : q^(r*(r+a)) ≤ (1/3:ℝ)^r :=
      (pow_le_pow_of_le_one hq.le qlt.le exponent).trans (pow_le_pow_left₀ hq.le hq3 r)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rectangleTerm q a r from
      div_nonneg (pow_nonneg hq.le _) (mul_nonneg (etaPos _).le (etaPos _).le))]
    apply (div_le_iff₀ (mul_pos (etaPos _) (etaPos _))).2
    calc
      q^(r*(r+a)) ≤ (1/3:ℝ)^r := num
      _ = major r * (1/4) := by dsimp [major]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by dsimp [major]; positivity)
  have summ (a : ℕ) := smajor.of_norm_bounded (bound a)
  have up (a r : ℕ) : q^r * rectangleTerm q a r =
      (1-q^(r+a+1)) * rectangleTerm q (a+1) r := by
    have powers : q^r*q^(r*(r+a)) = q^(r*(r+(a+1))) := by rw [←pow_add]; congr 1; ring
    unfold rectangleTerm
    rw [show r+(a+1)=r+a+1 by omega,etaRect_succ q (r+a)]
    field_simp [(etaPos r).ne',(etaPos (r+a)).ne',(fpos (r+a)).ne']
    linear_combination powers
  have down (a r : ℕ) : (1-q^(r+1))*rectangleTerm q a (r+1) =
      q^(r+a+1) * rectangleTerm q (a+1) r := by
    have powers : q^((r+1)*(r+(a+1))) = q^(r+a+1)*q^(r*(r+(a+1))) := by
      rw [←pow_add]; congr 1; ring
    unfold rectangleTerm
    rw [show r+1+a = r+(a+1) by omega,etaRect_succ q r]
    field_simp [(etaPos r).ne',(etaPos (r+(a+1))).ne',(fpos r).ne']
    linear_combination powers
  have partialSums (a n : ℕ) :
      (∑ r ∈ Finset.range (n+1), rectangleTerm q a r) =
      (∑ r ∈ Finset.range (n+1), rectangleTerm q (a+1) r) -
        q^(n+a+1)*rectangleTerm q (a+1) n := by
    induction n with
    | zero =>
      have start := up a 0
      simp only [pow_zero,one_mul,Nat.zero_add] at start
      simpa only [Finset.sum_range_one,Nat.zero_add,sub_mul,one_mul] using start
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n+1),Finset.sum_range_succ _ (n+1),ih]
      linarith [up a (n+1),down a n]
  have pows := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le qlt
  have same (a : ℕ) : (∑' r, rectangleTerm q a r) = ∑' r, rectangleTerm q (a+1) r := by
    have left := (summ a).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have right := (summ (a+1)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have pref : Tendsto (fun n : ℕ => q^(n+a+1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Nat.add_assoc] using pows.comp (tendsto_add_atTop_nat (a+1))
    have vanish := pref.mul (summ (a+1)).tendsto_atTop_zero
    have h := right.sub vanish
    apply tendsto_nhds_unique left
    simpa only [Function.comp_def,← partialSums,zero_mul,sub_zero] using h
  have constS (a : ℕ) : (∑' r, rectangleTerm q a r) = ∑' r, rectangleTerm q 0 r := by
    induction a with
    | zero => rfl
    | succ a ih => exact (same a).symm.trans ih
  have points (r : ℕ) : Tendsto (fun a => rectangleTerm q a r) atTop
      (𝓝 (if r=0 then 1/c else 0)) := by
    cases r with
    | zero =>
      have e0 : etaRect q 0 = 1 := by simp [etaRect]
      have h : Tendsto (fun a => (etaRect q a)⁻¹) atTop (𝓝 c⁻¹) := etaLim.inv₀ cPos.ne'
      simpa [rectangleTerm,e0,one_div] using h
    | succ r =>
      have z : Tendsto (fun a : ℕ => q^(r+1+a)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,Nat.add_comm (r+1)] using pows.comp (tendsto_add_atTop_nat (r+1))
      have num := z.pow (r+1)
      have den : Tendsto (fun a => etaRect q (r+1) * etaRect q (r+1+a)) atTop
          (𝓝 (etaRect q (r+1)*c)) := by
        simpa only [Function.comp_def,Nat.add_comm (r+1)] using
          (etaLim.comp (tendsto_add_atTop_nat (r+1))).const_mul (etaRect q (r+1))
      have h : Tendsto (fun a : ℕ => (q^(r+1+a))^(r+1) /
          (etaRect q (r+1)*etaRect q (r+1+a))) atTop
          (𝓝 (0^(r+1)/(etaRect q (r+1)*c))) := num.div den (mul_pos (etaPos _) cPos).ne'
      simpa [rectangleTerm,←pow_mul,Nat.mul_comm (r+1)] using h
  have limit := tendsto_tsum_of_dominated_convergence smajor points (Eventually.of_forall bound)
  have finalLim : Tendsto (fun _ : ℕ => ∑' r, rectangleTerm q 0 r) atTop (𝓝 (1/c)) := by
    have atom : (∑' k : ℕ, if k=0 then 1/c else 0) = 1/c := tsum_ite_eq 0 (fun _ => 1/c)
    simpa only [constS,atom] using limit
  exact (constS m).trans (tendsto_nhds_unique tendsto_const_nhds finalLim)

/-- The precise weights used by R3.H1 sum to one and have mean p-torsion size two. -/
theorem first_rank_weight_total_and_mean (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    HasSum (firstRankWeight p) 1 ∧
      HasSum (fun r => (p:ℝ)^r * firstRankWeight p r) 2 := by
  let q := (p:ℝ)⁻¹
  let c := ∏' j : ℕ, (1-q^(j+1))
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp3 : (3:ℝ) ≤ p := by
    exact_mod_cast (show 3 ≤ p by have := (Fact.out : p.Prime).two_le; omega)
  have hq : 0 < q := inv_pos.mpr hp
  have hq3 : q ≤ 1/3 := by
    simpa only [q,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<3) hp3
  have qlt : q < 1 := by linarith
  have em (j : ℕ) : (1/2:ℝ) ≤ etaRect q j := by
    have h := (etaRect_bounds hq hq3 j).1
    have : 0 ≤ (1/3:ℝ)^j := by positivity
    linarith
  have ep (j : ℕ) : 0 < etaRect q j := lt_of_lt_of_le (by norm_num) (em j)
  have g := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le qlt)
  have prodq : Multipliable (fun j : ℕ => 1-q^(j+1)) := by
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable g.neg
  have cl : Tendsto (etaRect q) atTop (𝓝 c) := prodq.hasProd.tendsto_prod_nat
  have cp : 0<c := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (ge_of_tendsto' cl em)
  have rows (m : ℕ) : HasSum (fun r => c*rectangleTerm q m r) 1 := by
    have val := durfee_rectangle_mass hq hq3 m
    change (∑' r, rectangleTerm q m r) = 1/c at val
    have hs : Summable (rectangleTerm q m) := by
      by_contra no
      rw [tsum_eq_zero_of_not_summable no] at val
      exact (one_div_ne_zero cp.ne') val.symm
    have h := hs.hasSum.mul_left c
    simpa only [val,mul_one_div_cancel cp.ne'] using h
  have wt (r : ℕ) : firstRankWeight p r = c*rectangleTerm q 0 r := by
    have base : cohenLenstraWeight p 0 Unit = c := by
      simp only [cohenLenstraWeight,Nat.add_zero,pow_zero,one_mul,zpow_neg,zpow_natCast,c,q,inv_pow]
      simp
    unfold firstRankWeight
    rw [base]
    apply congrArg (fun x : ℝ => c*x)
    simp [rectangleTerm,etaRect,q,inv_pow,pow_two,div_eq_mul_inv,mul_comm,mul_left_comm]
  have unitMass : HasSum (firstRankWeight p) 1 := by simpa only [←wt] using rows 0
  have shift (r : ℕ) : ((p:ℝ)^(r+1)-1)*firstRankWeight p (r+1) = c*rectangleTerm q 1 r := by
    have pp : (p:ℝ)^(r+1) = (q^(r+1))⁻¹ := by simp [q]
    have qp : 0 < 1-q^(r+1) := sub_pos.mpr (pow_lt_one₀ hq.le qlt (by omega))
    have powers : q^((r+1)*(r+1)) = q^(r+1)*q^(r*(r+1)) := by rw [←pow_add]; congr 1; ring
    rw [wt,pp]
    simp only [rectangleTerm,Nat.add_zero,powers,etaRect_succ q r]
    field_simp [(ep r).ne',qp.ne',pow_ne_zero (r+1) hq.ne']
  have excess := (hasSum_nat_add_iff (f := fun r => ((p:ℝ)^r-1)*firstRankWeight p r) 1).mp
    (show HasSum (fun r : ℕ => ((p:ℝ)^(r+1)-1)*firstRankWeight p (r+1)) 1 by
       simpa only [shift] using rows 1)
  have ex : HasSum (fun r => ((p:ℝ)^r-1)*firstRankWeight p r) 1 := by simpa using excess
  refine ⟨unitMass,?_⟩
  convert ex.add unitMass using 1
  · funext r
    change _ = ((p:ℝ)^r-1)*firstRankWeight p r + firstRankWeight p r
    ring
  · norm_num

end Syxtek.CohenLenstra
