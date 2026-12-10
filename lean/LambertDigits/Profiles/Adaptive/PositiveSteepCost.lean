import LambertDigits.Profiles.Adaptive.PositiveSteepRecords
import LambertDigits.Profiles.Adaptive.PositiveSteepRates
import LambertDigits.Profiles.Adaptive.AdaptiveRemainderAP

/-! # The complete actual AP entropy rate of the steep remainder

The V moment and the excess moment are both proved on the source used here.
The paired Option-vector is a finite actual record; no model independence
and no moment premise remain in the final all-scale entropy rate.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy PositiveEntropy PositiveSource
open LambertDigits.Arithmetic.Model.PaperParameter (nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual full
steep-record budget with both source moments discharged.
-/
theorem steepRestAPMeanEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
        0 ≤ steepRestAPMean B s Y hN ∧
        steepRestAPMean B s Y hN ≤ ((offsets B s Y).card : ℝ)*
          (rareReadEntropyBound (LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)) (24*nu Y)+
           rareReadEntropyBound (LambertDigits.Arithmetic.Model.divisorDensity (dilation s Y)) (6*(16*exp 9))) := by
  filter_upwards [remainderMixtureMeanEventually hK hs,offsetsLeScaleEventually s hB]
    with Y hM hT
  obtain ⟨hN,hM⟩ := hM
  refine ⟨hN,steepRestAPMeanNonneg B s Y hN,?_⟩
  apply steepRestAPMeanBound B s Y hN _ hT
  intro t ht
  exact hM (fun _ => t) (fun _ => hT t ht)

/-- Paper: prop:positive (Proposition F.32), the actual normalized
AP-average steep entropy, zero off its branch and before the source exists.
-/
def steepRestAPCost (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  if hN : 2*(frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y then
    if (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y then
      steepRestAPMean B s Y hN /
        ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ))
    else 0
  else 0

/-- Paper: prop:positive (Proposition F.32), nonnegativity on every
scale, including the branch where no steep record is requested.
-/
theorem steepRestAPCostNonneg (B : ℕ) (s : ℕ → ℝ) (Y : ℝ) :
    0 ≤ steepRestAPCost B s Y := by
  unfold steepRestAPCost
  split_ifs with hN hsteep
  · exact div_nonneg (steepRestAPMeanNonneg B s Y hN) (by positivity)
  · exact le_rfl
  · exact le_rfl

/-- Paper: prop:positive (Proposition F.32), the complete genuine
steep V/excess record has AP entropy o(M ell), through all real scales.
Every arithmetic moment and every read-mask mean has been proved.
-/
theorem steepRestAPCostTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (steepRestAPCost B s) atTop (𝓝 0) := by
  have hmajor := ((steepRemainderReadCostTendsto hK hs (C := 24) (by norm_num)).add
    (excessReadCostTendsto hK hs)).const_mul (8 : ℝ)
  simp only [add_zero,mul_zero] at hmajor
  apply squeeze_zero' (Eventually.of_forall fun Y => steepRestAPCostNonneg B s Y) _ hmajor
  filter_upwards [steepRestAPMeanEventually hK hs hB,offsetFieldCapacityEventually s hB,
    nu_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.ell_tendsto.eventually_ge_atTop 1] with Y hbound hfield hnu hell
  change 1 ≤ ell Y at hell
  obtain ⟨hN,hmean0,hmean⟩ := hbound
  have hρ0 := LambertDigits.Arithmetic.Model.divisor_density_nonneg (dilation s Y)
  have hρ1 := LambertDigits.Arithmetic.Model.divisor_density_le_one (dilation s Y)
  have hV0 := rareReadEntropyBoundNonneg hρ0 hρ1
    (show 0 ≤ (24 : ℝ)*nu Y by positivity)
  have hE0 := rareReadEntropyBoundNonneg hρ0 hρ1
    (show 0 ≤ (6 : ℝ)*(16*exp 9) by positivity)
  unfold steepRestAPCost
  rw [dif_pos hN]
  by_cases hsteep : (lambda Y)^(-1/4 : ℝ) ≤ initialSlope s Y
  · rw [if_pos hsteep]
    simp only [steepMomentBound,if_pos hsteep]
    have hM : 0 < (LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card :=
      dilations_card_pos (dilationPos s Y)
    have he : (0 : ℝ) < ell Y := by exact_mod_cast (show 0 < ell Y by omega)
    have hden : 0 < (LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card*(ell Y : ℝ) := by positivity
    apply (div_le_iff₀ hden).mpr
    have hfieldCost := mul_le_mul_of_nonneg_right hfield (add_nonneg hV0 hE0)
    nlinarith [hmean.trans hfieldCost]
  · rw [if_neg hsteep]
    simp only [steepMomentBound,if_neg hsteep]
    exact mul_nonneg (by norm_num) (add_nonneg
      (rareReadEntropyBoundNonneg hρ0 hρ1 le_rfl) hE0)

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.steepRestAPCostTendsto
