import LambertDigits.Normality.Divergence.Pisot.FrameData
import LambertDigits.Normality.Divergence.Pisot.NaturalFrameScale
import LambertDigits.Normality.Divergence.Pisot.RemainderLimit
import LambertDigits.Normality.Divergence.Pisot.ExpectedGain
import LambertDigits.Pisot.Transfer.NatScales

/-!
# All arithmetic and measurable fields of the actual multiplicative frame

Only the two geometric inputs remain as arguments: the genuine common-cut
reconstruction cost and the genuine cube atom cap. The expected gain is
already supplied by the actual pivot construction on this same source.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Paper: prop:frame (Proposition F.11), every measurable arithmetic frame field from the actual signed source. -/
theorem frame_measurable_hypotheses {a q : ℕ} (d : MStarDataDiv a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    {κ : ℝ} (hκ : 0 < κ) (J : ℕ) (hJ : 0 < J) :
    let F := multiplicativeFramework d hA v kernel x κ J hJ
    ∀ (hrek : Tendsto (fun Y : ℕ => (F.scale (Y : ℝ)).reconstructionCost
        (cubeThetaMeasure q J) F.a /
        ((F.scale (Y : ℝ)).M * (F.scale (Y : ℝ)).ell : ℝ)) atTop (𝓝 0))
      (hatom : ∀ᶠ Y : ℕ in atTop, ∀ θ s w z e,
        (∑' ω, if (F.scale (Y : ℝ)).modelName θ s w ((F.scale (Y : ℝ)).zStar s ω) = z ∧
            (F.scale (Y : ℝ)).eta s w ((F.scale (Y : ℝ)).zStar s ω) = e
          then (F.scale (Y : ℝ)).p s ω else 0) ≤
        (∑' ω, if (F.scale (Y : ℝ)).eta s w ((F.scale (Y : ℝ)).zStar s ω) = e
          then (F.scale (Y : ℝ)).p s ω else 0) *
            (2 : ℝ) ^ (-(F.scale (Y : ℝ)).gain s w e)),
      F.MeasurableAssumptions (cubeThetaMeasure q J) natScales := by
  dsimp only
  intro hrek hatom
  have hquelle := eventually_multiplicative_source_fields d
  have hfilter : FrameworkData.scalesFilter natScales = atTop ⊓ 𝓟 natScales := rfl
  refine {
    unbounded := natScales_filter_neBot
    h_pos := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hA.1
    alphabetNames := multiplicative_framework_alphabet_names d hA v kernel x κ J hJ
    alphabet_card := (matrixAlphabetK_spec hA J hJ).2.1
    alphabet_rate := (matrixAlphabetK_spec hA J hJ).2.2
    D_tendsto := ?_
    ell_tendsto := ?_
    ellSmall := ?_
    modulusSmall := ?_
    errorZero := ?_
    gainErrorZero := ?_
    laws := ?_
    sourceUniform := ?_
    modelFinite := ?_
    coupling := ?_
    remainderFinite := ?_
    remainderSmall := ?_
    modelAlphabet := ?_
    reconstruct := ?_
    gain_nonneg := ?_
    atomBound := ?_
    gain := ?_
    symbolsMeasurable := ?_
    modelCoordinatesMeasurable := ?_
  }
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, multiplicative_framework_scale_nat_cast, multiplicativeNatFrameworkScale, Nat.floor_natCast] using
      (Exponential.ActiveParameters.D_tendsto d)
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, multiplicative_framework_scale_nat_cast, multiplicativeNatFrameworkScale, Nat.floor_natCast] using
      (Exponential.ActiveParameters.ell_tendsto d)
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, multiplicative_framework_scale_nat_cast, multiplicativeNatFrameworkScale, Nat.floor_natCast,
      multiplicativeEll, Function.comp_def] using
      d.wordLengthNat_div_scale_tendsto_zero
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, multiplicative_framework_scale_nat_cast, multiplicativeNatFrameworkScale, Nat.floor_natCast,
      FrameworkScale.N, multiplicativeN, Exponential.ActiveParameters.N,
      MStarDataDiv.activeSampleSizeNat, multiplicativeD, Exponential.ActiveParameters.D, Nat.cast_mul] using
      modulus_add_dilation_div_sample_tendsto_zero d
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, Nat.floor_natCast] using sieveError_tendsto_zero d
  · rw [hfilter, tendsto_natScales_iff]
    have hgain := multiplicative_gain_error_tendsto d hA.1 hκ
    apply hgain.congr'
    filter_upwards [] with Y
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    simp only [multiplicativeNatFrameworkScale,
      FrameworkScale.M, FrameworkScale.middleGain, multiplicativeGainError,
      multiplicativeGainMean, multiplicativeDilation, Fintype.card_coe, dilations]
  · rw [hfilter, eventually_natScales_iff]
    apply Eventually.of_forall
    intro Y
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact (fun s =>
      ⟨multiplicative_mass_nat_nonneg d Y s, multiplicative_mass_nat_has_sum d Y s⟩)
  · rw [hfilter, eventually_natScales_iff]
    filter_upwards [hquelle] with Y hY
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    intro s n
    simpa only [multiplicativeNatFrameworkScale, FrameworkScale.N, multiplicativeN, Exponential.ActiveParameters.N,
      MStarDataDiv.activeSampleSizeNat, multiplicativeD, Exponential.ActiveParameters.D, Nat.cast_mul]
      using congrFun (hY s).2.2.1 n
  · rw [hfilter, eventually_natScales_iff]
    filter_upwards [hquelle] with Y hY
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact fun s => (hY s).2.2.2.1
  · rw [hfilter, eventually_natScales_iff]
    filter_upwards [hquelle] with Y hY
    dsimp (config := { instances := true }) only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast, Nat.floor_natCast]
    exact fun s => (hY s).2.2.2.2
  · rw [hfilter, eventually_natScales_iff]
    apply Eventually.of_forall
    intro Y
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact fun s omega => multiplicative_w_nat_mem d Y s omega
  · rw [hfilter, tendsto_natScales_iff]
    apply (multiplicative_mean_remainder_entropy_tendsto d).congr'
    filter_upwards [] with Y
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    rfl
  · rw [hfilter, eventually_natScales_iff]
    exact Eventually.of_forall (fun Y =>
      multiplicative_framework_model_alphabet d hA v kernel x κ J hJ (Y : ℝ))
  · rw [hfilter, tendsto_natScales_iff]
    exact hrek
  · rw [hfilter, eventually_natScales_iff]
    filter_upwards [eventually_multiplicative_gain_nat_nonneg d hA.1 hκ] with Y hY
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact hY
  · rw [hfilter, eventually_natScales_iff]
    exact hatom
  · rw [hfilter, eventually_natScales_iff]
    filter_upwards [eventually_multiplicative_gain_mean_framework (d := d)
      (κ := κ) hA.1] with Y hY
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    simpa only [multiplicativeNatFrameworkScale,
      FrameworkScale.M, FrameworkScale.middleGain, multiplicativeGainError,
      multiplicativeGainMean, multiplicativeDilation, Fintype.card_coe, dilations] using
      hY
  · intro m
    exact measurable_cubeFrameSymbols A J hJ x m
  · rw [hfilter, eventually_natScales_iff]
    apply Eventually.of_forall
    intro Y
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact (fun s w z r k =>
      multiplicative_model_name_measurable d A β v kernel J hJ Y s w z r k)

end LambertDigits.Normality.Divergence.Pisot

#check @LambertDigits.Normality.Divergence.Pisot.frame_measurable_hypotheses
#print axioms LambertDigits.Normality.Divergence.Pisot.frame_measurable_hypotheses
