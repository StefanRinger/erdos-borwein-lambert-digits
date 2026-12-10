

import LambertDigits.Applications.Extensions.CrtScopeNaturalDensity
import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Averages.Basic.LogAverage
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:additive-shift-scope (Remark 4.3), the strict numerical
gap above the Poisson(1) zero probability. -/
theorem crtScopeVoidFractionGtExp : Real.exp (-1) < (457 / 1225 : ℝ) := by
  have he : (163 / 60 : ℝ) < Real.exp 1 :=
    (by norm_num : (163 / 60 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have hinv : (Real.exp 1)⁻¹ < (60 / 163 : ℝ) := by
    apply (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).2
    simpa using he
  rw [Real.exp_neg]
  exact hinv.trans (by norm_num)

/-- A positive-prefix density for a bounded indicator also gives its
ordinary Cesàro limit; the two boundary values contribute at most 1/N. -/
theorem indicatorRangeDensityOfPositivePrefix (P : ℕ → Prop) {d : ℝ}
    (h : Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion P) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, if P n then (1 : ℝ) else 0) / N)
      atTop (𝓝 d) := by
  let a : ℕ → ℝ := fun n => if P n then 1 else 0
  have ha (n : ℕ) : 0 ≤ a n ∧ a n ≤ 1 := by
    dsimp [a]
    split_ifs <;> norm_num
  have hprefix (N : ℕ) : LambertDigits.Resonance.ZeroBlocks.predicateProportion P N =
      (∑ n ∈ Icc 1 N, a n) / N := by
    have hI : Ioc 0 N = Icc 1 N := by ext n; simp; omega
    simp only [LambertDigits.Resonance.ZeroBlocks.predicateProportion, hI, card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, a]
  have hsum (N : ℕ) :
      (∑ n ∈ range N, a n) + a N = (∑ n ∈ Icc 1 N, a n) + a 0 := by
    rw [← sum_range_succ, LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one, sum_range_succ']
  have hsmall : Tendsto (fun N : ℕ => (a 0 - a N) / N) atTop (𝓝 0) := by
    have hbound : ∀ᶠ N : ℕ in atTop, |(a 0 - a N) / N| ≤ 1 / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
      rw [abs_div, hNabs]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      apply abs_le.mpr
      constructor <;> linarith [(ha 0).1, (ha 0).2, (ha N).1, (ha N).2]
    have hz := squeeze_zero' (Eventually.of_forall (fun N => abs_nonneg ((a 0 - a N) / N)))
      hbound tendsto_one_div_atTop_nhds_zero_nat
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using hz
  have hout := h.add hsmall
  rw [add_zero] at hout
  refine hout.congr' (Eventually.of_forall fun N => ?_)
  rw [hprefix, ← add_div]
  dsimp only [a]
  congr 1
  have hs := hsum N
  dsimp only [a] at hs
  linarith

/-- Paper: rem:additive-shift-scope (Remark 4.3), the same periodic
subfamily has logarithmic density 457/1225. -/
theorem crtScopeVoidLogDensity :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, if crtScopeVoid n then (1 : ℝ) / n else 0) / Real.log N)
      atTop (𝓝 (457 / 1225 : ℝ)) := by
  have h := LambertDigits.Averages.tendsto_logAvg_of_tendsto_avg
    (fun n => if crtScopeVoid n then (1 : ℝ) else 0)
    (fun n => by split_ifs <;> norm_num)
    (fun n => by split_ifs <;> norm_num)
    (indicatorRangeDensityOfPositivePrefix crtScopeVoid crtScopeVoidNaturalDensity)
  simpa only [ite_div, zero_div] using h

/-- Paper: rem:additive-shift-scope (Remark 4.3), the zero-multiplicity
logarithmic frequency of the constructed nonnegative additive function cannot
converge to the claimed Poisson(1) value. -/
theorem crtScopeNotPoissonZero :
    ¬ Tendsto (LambertDigits.Additive.Model.logFrequency crtScopeShift 0) atTop (𝓝 (Real.exp (-1))) := by
  intro h
  have hn := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hle : ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Icc 1 N, if crtScopeVoid n then (1 : ℝ) / n else 0) / Real.log N ≤
        LambertDigits.Additive.Model.logFrequency crtScopeShift 0 (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    unfold LambertDigits.Additive.Model.logFrequency
    rw [Nat.floor_natCast]
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    apply sum_le_sum
    intro n _
    by_cases hc : crtScopeVoid n
    · simp [hc, crtScopeVoidHasZeroMultiplicity hc]
    · simp only [hc, if_false]
      split_ifs <;> positivity
  have hbound : (457 / 1225 : ℝ) ≤ Real.exp (-1) :=
    le_of_tendsto_of_tendsto crtScopeVoidLogDensity hn hle
  exact (not_le_of_gt crtScopeVoidFractionGtExp) hbound

/-- Paper: rem:additive-shift-scope (Remark 4.3), the complete concrete
nonnegative additive CRT counterexample, including its genuine zero fibers
and the failure of the logarithmic Poisson(1) zero law. -/
theorem nonnegativeAdditiveScopeCounterexample :
    LambertDigits.Additive.Model.additive crtScopeShift ∧
      (∀ p : ℕ, p.Prime → crtScopeShift p = 44100) ∧
      (∀ m : ℕ, crtScopeVoid m → LambertDigits.Additive.Model.H crtScopeShift m = 0) ∧
      Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion crtScopeVoid)
        atTop (𝓝 (457 / 1225 : ℝ)) ∧
      ¬ Tendsto (LambertDigits.Additive.Model.logFrequency crtScopeShift 0)
        atTop (𝓝 (Real.exp (-1))) :=
  ⟨crtScopeShiftAdditive, crtScopeShiftPrime,
    fun _ => crtScopeVoidHasZeroMultiplicity, crtScopeVoidNaturalDensity,
    crtScopeNotPoissonZero⟩

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.crtScopeVoidFractionGtExp
#print axioms LambertDigits.Applications.Extensions.indicatorRangeDensityOfPositivePrefix
#print axioms LambertDigits.Applications.Extensions.crtScopeVoidLogDensity
#print axioms LambertDigits.Applications.Extensions.crtScopeNotPoissonZero
#print axioms LambertDigits.Applications.Extensions.nonnegativeAdditiveScopeCounterexample
