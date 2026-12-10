import LambertDigits.Profiles.Adaptive.PositiveRangeGrowth

/-! # The complete initial pivot range is small relative to the margin -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open PositiveTower
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual central
range after the initial cutoff is o(B^(-L0)), with F and e_r retained.
-/
theorem initialPivotRangeRelativeTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y =>
      (4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
        comparisonError c s Y)*baseWeight B (initialCutoff B Y)/baseWeight B (blockMargin s Y))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hCb⟩ := centralRangeExpLambdaEventually hK hs
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlimit : Tendsto (fun Y => C*lambda Y^2*exp (-lambda Y)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp lambda_tendsto).const_mul C
    simp only [mul_zero] at h
    simpa only [Function.comp_def,mul_assoc] using h
  apply squeeze_zero' _ _ hlimit
  · filter_upwards [initialSlopeNonneg hK] with Y hs0
    have hF : 0 ≤ comparisonFactor c Γ s Y :=
      zero_le_one.trans (comparisonFactorGeOne hK.gammaGeOne c s Y)
    have hu : 0 ≤ radius s Y := sqrt_nonneg _
    have he : 0 ≤ comparisonError c s Y := by unfold comparisonError; positivity
    exact div_nonneg (mul_nonneg (by positivity) (baseWeightPositive hB _).le)
      (baseWeightPositive hB _).le
  · filter_upwards [hCb,blockMarginPowerBound hK hs hB,
      lambda_tendsto.eventually_ge_atTop 0] with Y hR hL hlam
    have hu : 0 ≤ C*lambda Y^2*exp (lambda Y) := by positivity
    have hfirst := mul_le_mul hR (initialCutoffWeightBound hB Y)
      (baseWeightPositive hB (initialCutoff B Y)).le hu
    have hsecond := mul_le_mul hfirst hL (pow_nonneg hB0.le _)
      (mul_nonneg hu (exp_pos _).le)
    calc
      _ = (4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
          comparisonError c s Y)*baseWeight B (initialCutoff B Y)*(B : ℝ)^blockMargin s Y := by
        simp only [baseWeight,div_eq_mul_inv,inv_inv,one_mul]
      _ ≤ (C*lambda Y^2*exp (lambda Y)*exp (-4*lambda Y))*exp (lambda Y) := hsecond
      _ = C*lambda Y^2*exp (-2*lambda Y) := by
        rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
        congr 1
        ring
      _ ≤ C*lambda Y^2*exp (-lambda Y) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

/-- Paper: prop:positive (Proposition F.32), the entire starting
pivot range tends to zero at the actual initial cutoff.
-/
theorem initialPivotRangeTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => 2*
      (4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
        comparisonError c s Y)*baseWeight B (initialCutoff B Y)) atTop (𝓝 0) := by
  have h := ((initialPivotRangeRelativeTendsto hK hs hB).mul
    (blockMarginWeightTendsto hK hs hB)).const_mul 2
  simp only [mul_zero] at h
  apply h.congr
  intro Y
  rw [div_mul_cancel₀ _ (baseWeightPositive hB _).ne']
  ring

/-- Paper: prop:positive (Proposition F.32), the actual full pivot
range fits inside the digit-target gap one half.
-/
theorem initialPivotRangeSmallEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, 2*
      (4*comparisonFactor c Γ s Y*radius s Y*initialSlope s Y*sqrt (poissonMean s Y)+
        comparisonError c s Y)*baseWeight B (initialCutoff B Y) < 1/2 :=
  (initialPivotRangeTendsto hK hs hB).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.initialPivotRangeRelativeTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.initialPivotRangeSmallEventually
