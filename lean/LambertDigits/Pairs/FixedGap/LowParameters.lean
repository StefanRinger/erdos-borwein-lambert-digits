import LambertDigits.Pairs.FixedGap.RecordedBounds
import LambertDigits.Pairs.FixedGap.MeanEstimates
import LambertDigits.Collision.FrequencyRates

/-! # The recorded correction fits the actual smoothing window -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the fixed correction
constant retains A₀ and the signed target through its absolute value. -/
def recordedShiftConstant {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
    (m : ℤ) : ℝ := 1 + initialExponent d + d.C + |(m : ℝ)|

/-- Paper: lem:sg-progressions (Lemma C.2), positivity of the
fixed correction constant. -/
theorem recordedShiftConstantPositive {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (m : ℤ) : 0 < recordedShiftConstant d m := by
  have hA := initialExponentNonnegative d
  have hC := d.one_le_C
  have hm := abs_nonneg (m : ℝ)
  unfold recordedShiftConstant
  linarith

/-- Paper: lem:sg-progressions (Lemma C.2), every exceptional
prime is eventually among the actually recorded primes. -/
theorem exceptionalPrimesEventuallySmall {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) :
    ∀ᶠ u : ℝ in atTop, d.S₀ ⊆ smallPrimes u := by
  filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop ((d.S₀.sup id : ℕ) : ℝ),
    lambdaTendstoAtTop.eventually_ge_atTop 1] with u hu hlam
  intro p hp
  have hpBound : (p : ℝ) ≤ LambertDigits.Correlation.Interface.lam u :=
    (show (p : ℝ) ≤ (d.S₀.sup id : ℕ) by exact_mod_cast Finset.le_sup (f := id) hp).trans hu
  have hpow : LambertDigits.Correlation.Interface.lam u ≤ LambertDigits.Correlation.Interface.lam u ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hlam (by decide : 1 ≤ 12)
  have hP : p ≤ primeCutoff u := by
    exact_mod_cast hpBound.trans (hpow.trans (Nat.le_ceil _))
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), d.S₀_prime p hp⟩

/-- Paper: lem:sg-progressions (Lemma C.2), the literal ceiling
budget lies between one and twice the squared logarithm eventually. -/
theorem tailBudgetBoundsEventually :
    ∀ᶠ u : ℝ in atTop, (1 : ℝ) ≤ tailBudget u ∧
      (tailBudget u : ℝ) ≤ 2 * Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2 := by
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1] with u hnu
  change 1 ≤ Real.log (LambertDigits.Correlation.Interface.lam u) at hnu
  have hs : (1 : ℝ) ≤ Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2 := one_le_pow₀ hnu
  have hl := Nat.le_ceil (Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2)
  have hh := Nat.ceil_lt_add_one (sq_nonneg (Real.log (LambertDigits.Correlation.Interface.lam u)))
  change _ ≤ (tailBudget u : ℝ) at hl
  change (tailBudget u : ℝ) < _ at hh
  exact ⟨hs.trans hl, by linarith⟩

/-- Paper: lem:sg-progressions (Lemma C.2), the complete globally
recorded correction is small compared with the literal kernel width. -/
theorem recordedShiftScaleEventually {c t : ℕ}
    (d : LambertDigits.Resonance.Natural.PureLocalFactors c t) (m : ℤ) :
    ∀ᶠ u : ℝ in atTop,
      recordedShiftConstant d m * tailBudget u ≤ LambertDigits.Collision.L₀ u := by
  have hlim : Tendsto
      (fun u : ℝ => recordedShiftConstant d m * ((tailBudget u : ℝ) / LambertDigits.Collision.L₀ u))
      atTop (𝓝 0) := by
    simpa only [mul_zero, tailBudget, LambertDigits.Collision.w, LambertDigits.Collision.lambda, LambertDigits.Correlation.Interface.lam] using
      LambertDigits.Collision.w_div_L₀_tendsto.const_mul (recordedShiftConstant d m)
  filter_upwards [LambertDigits.Collision.L₀_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u hL hu
  have he : recordedShiftConstant d m * (tailBudget u : ℝ) / LambertDigits.Collision.L₀ u ≤ 1 := by
    simpa only [mul_div_assoc] using hu
  exact (div_le_iff₀ hL).mp he |>.trans_eq (one_mul _)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.recordedShiftScaleEventually
