import LambertDigits.MultiValue.Model.Pisot.FrameData
import LambertDigits.MultiValue.Model.Pisot.NaturalFrameScale
import LambertDigits.MultiValue.Model.Pisot.RemainderLimit
import LambertDigits.MultiValue.Model.Pisot.ExpectedGain
import LambertDigits.Pisot.Transfer.NatScales

/-!
# All arithmetic and measurable fields of the actual multiplicative frame

Only the two geometric inputs remain as arguments: the genuine common-cut
reconstruction cost and the genuine cube atom cap. The explicit atom factor range and the actual gain-deficit limit are
passed separately; both are already proved for the adaptive full-card family.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model.Pisot
open LambertDigits.Normality.Divergence.Pisot (matrixAlphabetK_spec modulus_add_dilation_div_sample_tendsto_zero sieveError_tendsto_zero)

set_option backward.isDefEq.respectTransparency false

/-- Every measurable arithmetic frame field from the actual signed source.
-/
theorem frame_measurable_hypotheses {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℝ) (kernel : ℕ → Fin q → ℝ) (x : UnitAddTorus (Fin q))
    (theta : ℕ → ℝ) (P : ℕ → Exponential.SelectionParameters rank)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1)
    (hgainError : Tendsto (multiplicativeGainError d theta P β) atTop (𝓝 0))
    (J : ℕ) (hJ : 0 < J) :
    let F := multiplicativeFramework d hA v kernel x theta P J hJ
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
    alphabetNames := multiplicative_framework_alphabet_names d hA v kernel x theta P J hJ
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
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D_tendsto d.majorantModel)
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, multiplicative_framework_scale_nat_cast, multiplicativeNatFrameworkScale, Nat.floor_natCast] using
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.ell_tendsto d.majorantModel)
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, multiplicative_framework_scale_nat_cast, multiplicativeNatFrameworkScale, Nat.floor_natCast,
      multiplicativeEll, Function.comp_def] using
      d.wordLengthNat_div_scale_tendsto_zero
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, multiplicative_framework_scale_nat_cast, multiplicativeNatFrameworkScale, Nat.floor_natCast,
      FrameworkScale.N, multiplicativeN, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.N,
      LambertDigits.Normality.Divergence.MStarDataDiv.activeSampleSizeNat, multiplicativeD, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D, Nat.cast_mul] using
      modulus_add_dilation_div_sample_tendsto_zero d.majorantModel
  · rw [hfilter, tendsto_natScales_iff]
    simpa only [multiplicativeFramework, Nat.floor_natCast] using sieveError_tendsto_zero d.majorantModel
  · rw [hfilter, tendsto_natScales_iff]
    have hgain := hgainError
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
    simpa only [multiplicativeNatFrameworkScale, FrameworkScale.N, multiplicativeN, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.N,
      LambertDigits.Normality.Divergence.MStarDataDiv.activeSampleSizeNat, multiplicativeD, LambertDigits.Normality.Divergence.Exponential.ActiveParameters.D, Nat.cast_mul]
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
      multiplicative_framework_model_alphabet d hA v kernel x theta P J hJ (Y : ℝ))
  · rw [hfilter, tendsto_natScales_iff]
    exact hrek
  · rw [hfilter, eventually_natScales_iff]
    filter_upwards [eventually_multiplicative_gain_nat_nonneg d theta htheta] with Y hY
    dsimp only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact hY
  · rw [hfilter, eventually_natScales_iff]
    exact hatom
  · rw [hfilter, eventually_natScales_iff]
    filter_upwards [eventually_multiplicative_gain_mean_framework d theta P hA.1] with Y hY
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

end LambertDigits.MultiValue.Model.Pisot

#check @LambertDigits.MultiValue.Model.Pisot.frame_measurable_hypotheses
#print axioms LambertDigits.MultiValue.Model.Pisot.frame_measurable_hypotheses
