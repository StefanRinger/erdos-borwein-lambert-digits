import LambertDigits.Pairs.FixedGap.UnmarkedRelative
import LambertDigits.Pairs.FixedGap.NormalizationRate

/-! # The explicit relative error at every real dyadic scale -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), the mean-normalization
error log ell/ell is smaller than the stated ν²ell⁻¹/⁴ rate. -/
theorem normalizationErrorLeRelativeRate {u : ℝ} (hell : 1 ≤ LambertDigits.Correlation.Interface.lam u)
    (hnu : 1 ≤ log (LambertDigits.Correlation.Interface.lam u)) :
    log (LambertDigits.Correlation.Interface.lam u)/LambertDigits.Correlation.Interface.lam u ≤ relativeErrorRate u := by
  have hpow : (LambertDigits.Correlation.Interface.lam u)⁻¹ ≤ LambertDigits.Correlation.Interface.lam u^(-(1/4 : ℝ)) := by
    simpa only [Real.rpow_neg_one] using
      rpow_le_rpow_of_exponent_le hell (by norm_num : (-1 : ℝ) ≤ -(1/4 : ℝ))
  unfold relativeErrorRate
  calc
    _ = log (LambertDigits.Correlation.Interface.lam u)*(LambertDigits.Correlation.Interface.lam u)⁻¹ := div_eq_mul_inv _ _
    _ ≤ log (LambertDigits.Correlation.Interface.lam u)*LambertDigits.Correlation.Interface.lam u^(-(1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith)
      (rpow_nonneg (by linarith) _)

/-- Paper: cor:single-gap (Corollary 4.7), exact exponent counts
for t=1 have the stated relative error with the literal leading factor,
uniformly through all real dyadic scales. -/
theorem unmarkedDyadicRate (hProgressions : UniformProgressionLaw)
    {c : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c 1)
    (b : ℕ) (hb : 1 ≤ b) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      |2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*
        dyadicEventMass (fun n => exponentDifference d b n = m) u-1| ≤
          C*relativeErrorRate u := by
  obtain ⟨C, hC, hlocal⟩ := unmarkedRelativeLaw hProgressions d b hb m
  obtain ⟨K, hK, hnormalize⟩ := centralMassNormalizationRate
  refine ⟨4*C+K, by positivity, ?_⟩
  filter_upwards [hlocal, hnormalize, centralMassScaledBounds,
    lambdaTendstoAtTop.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1]
      with u hlocal hnormalize hmass hell hnu
  change 1 ≤ log (LambertDigits.Correlation.Interface.lam u) at hnu
  have hr : 0 ≤ relativeErrorRate u := by unfold relativeErrorRate; positivity
  have hnorm := hnormalize.trans (mul_le_mul_of_nonneg_left
    (normalizationErrorLeRelativeRate hell hnu) hK.le)
  have hY : 0 ≤ 2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u := by
    exact mul_nonneg (by positivity) (centralMassPositive u).le
  have hYbound : 2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u ≤ 4 := by
    nlinarith [hmass.2]
  have hh : |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u)*
      (dyadicEventMass (fun n => exponentDifference d b n = m) u/centralMass u)-1| ≤
        (4*C+K)*relativeErrorRate u := by
    calc
      _ = |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u)*
          (dyadicEventMass (fun n => exponentDifference d b n = m) u/centralMass u-1)+
          (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u-1)| := by congr 1; ring
      _ ≤ |(2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u)*
          (dyadicEventMass (fun n => exponentDifference d b n = m) u/centralMass u-1)|+
          |2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u-1| := abs_add_le _ _
      _ ≤ 4*(C*relativeErrorRate u)+K*relativeErrorRate u := by
        rw [abs_mul, abs_of_nonneg hY]
        exact add_le_add (mul_le_mul hYbound hlocal (abs_nonneg _) (by norm_num)) hnorm
      _ = _ := by ring
  have hp := (centralMassPositive u).ne'
  have he : (2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u)*
      (dyadicEventMass (fun n => exponentDifference d b n = m) u/centralMass u) =
        2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*
          dyadicEventMass (fun n => exponentDifference d b n = m) u := by field_simp
  simpa only [he] using hh

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.unmarkedDyadicRate
