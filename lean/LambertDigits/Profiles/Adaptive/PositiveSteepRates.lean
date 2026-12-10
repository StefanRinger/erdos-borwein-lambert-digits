import LambertDigits.Profiles.Adaptive.PositiveRareReading
import LambertDigits.Profiles.Adaptive.AdaptiveSteepBudget

/-! # Vanishing rare-read entropy on the literal steep scales

Only the branch-dependent logarithmic moment budget is needed. The
additional density times log(1/density) term is paid by the exact rare-read
entropy formula, so no independence or individual-AP excess moment enters.
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open PositiveEntropy
open LambertDigits.Arithmetic.Model.PaperParameter (nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual divisor
read density tends to zero at the adaptive scale.
-/
theorem readDensityTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun D : ℕ => LambertDigits.Arithmetic.Model.divisorDensity D*log (log (D : ℝ)))
      atTop (𝓝 0) := by
    simpa only [divisorDensityEqOctave] using LambertDigits.Averages.tendsto_octaveDensity_mul_loglog
  exact (LambertDigits.Averages.tendsto_nonneg_of_mul_loglog
    LambertDigits.Arithmetic.Model.divisor_density_nonneg hlog).comp (dilationTendsto hK hs)

/-- Paper: prop:positive (Proposition F.32), the true first-moment
scale restricted to the steep branch.
-/
def steepMomentBound (C : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  if (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y then C*nu Y else 0

/-- Paper: prop:positive (Proposition F.32), the actual logarithmic
moment cost vanishes even if flat and steep scales alternate.
-/
theorem steepMomentLogBudgetTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y => LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)*
      log (1+steepMomentBound C s Y)) atTop (𝓝 0) := by
  have hmajor := (steepMaskBudgetTendsto hK hs).const_mul (log (1+C)+1)
  simp only [mul_zero] at hmajor
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [nu_tendsto.eventually_ge_atTop 1] with Y hnu
    apply mul_nonneg (LambertDigits.Arithmetic.Model.divisor_density_nonneg _)
    apply log_nonneg
    unfold steepMomentBound
    split_ifs
    · nlinarith [mul_nonneg hC (show 0 ≤ nu Y by linarith)]
    · norm_num
  · filter_upwards [nu_tendsto.eventually_ge_atTop 1] with Y hnu
    have hlc : 0 ≤ log (1+C) := log_nonneg (by linarith)
    have hlnu := log_nonneg hnu
    by_cases hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y
    · simp only [steepMomentBound,steepMaskBudget,if_pos hsteep]
      have hnup : 0 < nu Y := by linarith
      have hlog : log (1+C*nu Y) ≤ log (1+C)+log (nu Y) := by
        have h := log_le_log (by positivity : 0 < 1+C*nu Y)
          (show 1+C*nu Y ≤ (1+C)*nu Y by nlinarith)
        simpa only [log_mul (show 1+C ≠ 0 by linarith) hnup.ne'] using h
      have hlog' : log (1+C*nu Y) ≤ (log (1+C)+1)*(1+log (nu Y)) := by
        nlinarith [mul_nonneg hlc hlnu]
      have h := mul_le_mul_of_nonneg_left hlog'
        (LambertDigits.Arithmetic.Model.divisor_density_nonneg (dilation s Y))
      nlinarith
    · simp only [steepMomentBound,steepMaskBudget,if_neg hsteep,add_zero,log_one,mul_zero]
      exact le_rfl

/-- Paper: prop:positive (Proposition F.32), the whole rare V-read
cost tends to zero, including its zero-density endpoint.
-/
theorem steepRemainderReadCostTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y => rareReadEntropyBound (LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y))
      (steepMomentBound C s Y)) atTop (𝓝 0) := by
  apply rareReadEntropyBoundVariableTendsto
    (fun Y => LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)) (steepMomentBound C s)
    (Eventually.of_forall fun Y => LambertDigits.Arithmetic.Model.divisor_density_nonneg _)
    (Eventually.of_forall fun Y => LambertDigits.Arithmetic.Model.divisor_density_le_one _)
    _ (readDensityTendsto hK hs) (steepMomentLogBudgetTendsto hK hs hC)
  filter_upwards [nu_tendsto.eventually_ge_atTop 1] with Y hnu
  unfold steepMomentBound
  split_ifs
  · exact mul_nonneg hC (by linarith)
  · exact le_rfl

/-- Paper: prop:positive (Proposition F.32), the true bounded
unconditional excess moment has vanishing rare-read entropy.
-/
theorem excessReadCostTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => rareReadEntropyBound (LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y))
      (6*(16*exp 9))) atTop (𝓝 0) :=
  rareReadEntropyBoundTendsto _ _ (by positivity)
    (Eventually.of_forall fun Y => LambertDigits.Arithmetic.Model.divisor_density_nonneg _)
    (Eventually.of_forall fun Y => LambertDigits.Arithmetic.Model.divisor_density_le_one _) (readDensityTendsto hK hs)

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.steepRemainderReadCostTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.excessReadCostTendsto
