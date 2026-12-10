import LambertDigits.Profiles.Adaptive.PositiveSlopeGrowth

/-! # The complete central range fits the literal initial reserve -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), the proved small
interval cap already bounds both comparison errors by sqrt(mu).
-/
theorem comparisonTermsLeRootMeanEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      comparisonFactor c Γ s Y ≤ sqrt (poissonMean s Y) ∧
      comparisonError c s Y ≤ sqrt (poissonMean s Y) := by
  filter_upwards [intervalCapBoundsEventually hK hs,
    (effectiveSpreadTendsto hK hs (poissonMeanDivLambdaTendsto hK hs)).eventually_gt_atTop 0]
      with Y hcap hA
  have hF := comparisonFactorGeOne hK.gammaGeOne c s Y
  have he : 1 ≤ comparisonError c s Y := by
    unfold comparisonError
    have h := Nat.cast_nonneg (α := ℝ) (comparisonSteps (12/c) s Y)
    linarith
  have hsmall : 18*comparisonError c s Y*comparisonFactor c Γ s Y <
      effectiveSpread (poissonMean s) s Y := by
    simpa only [one_mul] using (div_lt_iff₀ hA).mp hcap.2
  have hAup : effectiveSpread (poissonMean s) s Y ≤ sqrt (poissonMean s Y) := by
    simpa only [effectiveSpread,mul_one] using mul_le_mul_of_nonneg_left
      (min_le_right (initialSlope s Y) 1) (sqrt_nonneg (poissonMean s Y))
  have he0 : 0 ≤ comparisonError c s Y := zero_le_one.trans he
  have hF0 : 0 ≤ comparisonFactor c Γ s Y := zero_le_one.trans hF
  have heF := mul_le_mul_of_nonneg_left hF he0
  have hFe := mul_le_mul_of_nonneg_right he hF0
  constructor <;> nlinarith [mul_nonneg he0 hF0]

/-- Paper: prop:positive (Proposition F.32), the full range,
including F and e_r, is at most C lambda² exp(lambda).
-/
theorem centralRangeExpLambdaEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
        comparisonError c s Y ≤ C*lambda Y^2*exp (lambda Y) := by
  obtain ⟨C,hC,hCb⟩ := initialSlopeExpLambdaEventually hK
  refine ⟨4*C+1,by positivity,?_⟩
  filter_upwards [hCb,comparisonTermsLeRootMeanEventually hK hs,chiLeHalfNu hK hs,
    poissonMeanLeLambda hK hs,lambda_tendsto.eventually_ge_atTop 1,
    initialSlopeNonneg hK] with Y hslope hterms hchi hmu hlam hs0
  have hlam0 : 0 ≤ lambda Y := by linarith
  have hnu : nu Y ≤ lambda Y := log_le_self hlam0
  have hroot : sqrt (poissonMean s Y) ≤ lambda Y :=
    sqrt_le_iff.mpr ⟨hlam0,by nlinarith⟩
  have hu : radius s Y ≤ lambda Y :=
    sqrt_le_iff.mpr ⟨hlam0,by nlinarith⟩
  have hu0 : 0 ≤ radius s Y := sqrt_nonneg _
  have hF0 : 0 ≤ comparisonFactor c Γ s Y :=
    zero_le_one.trans (comparisonFactorGeOne hK.gammaGeOne c s Y)
  have hmu0 := poissonMeanNonneg s Y
  have hsq := sq_sqrt hmu0
  have hprod : comparisonFactor c Γ s Y*radius s Y*sqrt (poissonMean s Y) ≤ lambda Y^2 := by
    calc
      _ = comparisonFactor c Γ s Y*(radius s Y*sqrt (poissonMean s Y)) := by ring
      _ ≤ sqrt (poissonMean s Y)*(radius s Y*sqrt (poissonMean s Y)) :=
        mul_le_mul_of_nonneg_right hterms.1 (mul_nonneg hu0 (sqrt_nonneg _))
      _ = radius s Y*poissonMean s Y := by
        nlinarith [congrArg (fun x : ℝ => radius s Y*x) hsq]
      _ ≤ lambda Y*lambda Y := mul_le_mul hu hmu hmu0 hlam0
      _ = lambda Y^2 := by ring
  have hfirst := mul_le_mul hslope hprod (by positivity)
    (show 0 ≤ C*exp (lambda Y) by positivity)
  have hexp : 1 ≤ exp (lambda Y) := one_le_exp_iff.mpr hlam0
  have he : comparisonError c s Y ≤ lambda Y^2*exp (lambda Y) := by
    have hlambda : lambda Y ≤ lambda Y^2 := by nlinarith
    have hexp' := mul_le_mul_of_nonneg_left hexp (sq_nonneg (lambda Y))
    nlinarith [hterms.2.trans hroot]
  nlinarith

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.centralRangeExpLambdaEventually
