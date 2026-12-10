import LambertDigits.Profiles.Adaptive.PositiveSquareTail
import LambertDigits.Profiles.Adaptive.PositiveFlatChangeRate

/-! # Actual candidate-loss rates at the literal adaptive scale -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual per-candidate prime-square loss.
-/
def squareExceptionRate (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  1/(dilation s Y : ℝ)+4*(frameworkModulus (dilation s Y) : ℝ)/sqrt (sampleScale s Y)

/-- Paper: prop:positive (Proposition F.32), the actual square loss vanishes uniformly over all source progressions.
-/
theorem squareExceptionRateTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (squareExceptionRate s) atTop (𝓝 0) := by
  change Tendsto (fun Y => 1/(dilation s Y : ℝ)+4*(frameworkModulus (dilation s Y) : ℝ)/sqrt (sampleScale s Y)) atTop (𝓝 0)
  have hD : Tendsto (fun Y => (dilation s Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (dilationTendsto hK hs)
  have hinv := tendsto_inv_atTop_zero.comp hD
  have hrest := (frameModulusDivSqrtTendsto hK hs).const_mul (4 : ℝ)
  simpa only [squareExceptionRate,one_div,mul_div_assoc,mul_zero,add_zero,Function.comp_def]
    using hinv.add hrest

/-- Paper: prop:positive (Proposition F.32), the actual Markov scale nu/sqrt(mu) vanishes.
-/
theorem nuDivSqrtMeanTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => nu Y/sqrt (poissonMean s Y)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun Y => nu Y/sqrt (lambda Y)) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow,pow_one] using
      logPowerOverLambdaPowerTendsto 1 (by norm_num : (0 : ℝ)<1/2)
  have hmajor : Tendsto (fun Y => (2*nu Y)/sqrt (lambda Y)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using hbase.const_mul 2
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0] with Y hnu
    exact div_nonneg hnu (sqrt_nonneg _)
  · filter_upwards [(poissonMeanDivLambdaTendsto hK hs).eventually
        (le_mem_nhds (by norm_num : (1/2 : ℝ)<1)),
      lambda_tendsto.eventually_gt_atTop 0,nu_tendsto.eventually_ge_atTop 0]
      with Y hratio hlam hnu
    have hmu : lambda Y/2 ≤ poissonMean s Y := by
      have hh := (le_div_iff₀ hlam).mp hratio
      linarith
    have hmup : 0 < poissonMean s Y := by linarith
    have hroot : sqrt (lambda Y) ≤ 2*sqrt (poissonMean s Y) := by
      nlinarith [sq_sqrt hlam.le,sq_sqrt hmup.le,sqrt_nonneg (lambda Y),
        sqrt_nonneg (poissonMean s Y)]
    apply (div_le_div_iff₀ (sqrt_pos.mpr hmup) (sqrt_pos.mpr hlam)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hroot hnu]

/-- Paper: prop:positive (Proposition F.32), the common arithmetic loss for both counters on every original candidate.
-/
def candidateRestLoss (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  24*nu Y/sqrt (poissonMean s Y)+squareExceptionRate s Y

/-- Paper: prop:positive (Proposition F.32), the genuine per-candidate arithmetic loss tends to zero through all scales.
-/
theorem candidateRestLossTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (candidateRestLoss s) atTop (𝓝 0) := by
  change Tendsto (fun Y => 24*nu Y/sqrt (poissonMean s Y)+squareExceptionRate s Y) atTop (𝓝 0)
  simpa only [mul_div_assoc,mul_zero,add_zero] using
    ((nuDivSqrtMeanTendsto hK hs).const_mul (24 : ℝ)).add (squareExceptionRateTendsto hK hs)

/-- Paper: prop:positive (Proposition F.32), the genuine square exception bound holds in each AP at every model offset.
-/
theorem squareExceptionAPEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
      ∀ a : Fin (frameworkModulus (dilation s Y)), ∀ t ∈ offsets B s Y,
        sampleEvent (naturalAPSample (sampleScale s Y) (frameworkModulus (dilation s Y)) a
          (framework_modulus_pos _) hN) (largePrimeSquare (dilation s Y) t) ≤ squareExceptionRate s Y := by
  filter_upwards [readScaleEventually hK hs,offsetsLeScaleEventually s hB] with Y hN hoff
  refine ⟨hN,?_⟩
  intro a t ht
  exact largePrimeSquareAPBound (framework_modulus_pos _) hN (dilationPos s Y)
    (fun p hp hpD => (primeCoprimeFrameModulus hp hpD).symm) a t (hoff t ht)

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.candidateRestLossTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.squareExceptionAPEventually
