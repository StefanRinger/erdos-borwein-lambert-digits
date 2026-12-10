

import LambertDigits.Foundations.Analytic.CommonTruncationRecovery
import LambertDigits.Normality.Divergence.Pisot.SourceMixture
import LambertDigits.Pisot.Transfer.ActiveArrayCode
import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.EntropyAdapter
import LambertDigits.Entropy.DirectSequences

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Averages.MatrixCore
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:truncation (Lemma A.12), the remaining hypotheses of
Proposition on all large real scales, with recovery deliberately absent.
-/
structure RemainingFrameHypotheses {Θ : Type*} [MeasurableSpace Θ]
    (F : FrameworkData Θ) : Prop where
  entropyPositive : 0 < F.h
  trueNamesInAlphabet : ∀ r θ m, name (F.a θ) r m ∈ F.alphabet r θ
  alphabetCardBound : ∀ r θ, (F.alphabet r θ).card ≤ F.K r
  alphabetRate : Tendsto (fun r : ℕ => Real.logb 2 (F.K r) / (r : ℝ)) atTop (𝓝 F.h)
  dilationTendsto : Tendsto (fun Y => (F.scale Y).D) atTop atTop
  lengthTendsto : Tendsto (fun Y => (F.scale Y).ell) atTop atTop
  lengthSmall : Tendsto (fun Y => ((F.scale Y).ell : ℝ) / Y) atTop (𝓝 0)
  modulusSmall : Tendsto (fun Y =>
    ((frameworkModulus (F.scale Y).D : ℝ) + (F.scale Y).D) / (F.scale Y).N Y)
    atTop (𝓝 0)
  couplingErrorTendsto : Tendsto F.error atTop (𝓝 0)
  gainErrorTendsto : Tendsto F.gainError atTop (𝓝 0)
  sourceLaws : ∀ᶠ Y in atTop,
    ∀ s, (∀ ω, 0 ≤ (F.scale Y).p s ω) ∧ HasSum ((F.scale Y).p s) 1
  sourceUniform : ∀ᶠ Y in atTop,
    ∀ s n, imageMass ((F.scale Y).p s) ((F.scale Y).source s) n =
      uniformMass (residueClassesSample ((F.scale Y).N Y) (frameworkModulus (F.scale Y).D) s) n
  modelEntropyFinite : ∀ᶠ Y in atTop,
    ∀ s, finiteEntropy ((F.scale Y).p s) ((F.scale Y).zStar s)
  coupling : ∀ᶠ Y in atTop,
    ∀ s, (∑' ω, if (F.scale Y).Z s ω ≠ (F.scale Y).zStar s ω
      then (F.scale Y).p s ω else 0) ≤ F.error Y
  remainderFinite : ∀ᶠ Y in atTop,
    ∀ s ω, (F.scale Y).W s ω ∈ (F.scale Y).restAlphabet
  remainderSmall : Tendsto (fun Y => (F.scale Y).meanRemainderEntropy /
    ((F.scale Y).M * (F.scale Y).ell : ℝ)) atTop (𝓝 0)
  modelNamesInAlphabet : ∀ᶠ Y in atTop,
    ∀ θ s w z d, (F.scale Y).modelName θ s w z d ∈ F.alphabet (F.scale Y).ell θ
  gainsNonnegative : ∀ᶠ Y in atTop, ∀ s w e, 0 ≤ (F.scale Y).gain s w e
  atomBound : ∀ᶠ Y in atTop, ∀ θ s w c e,
    (∑' ω, if (F.scale Y).modelName θ s w ((F.scale Y).zStar s ω) = c ∧
      (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
      then (F.scale Y).p s ω else 0) ≤
    (∑' ω, if (F.scale Y).eta s w ((F.scale Y).zStar s ω) = e
      then (F.scale Y).p s ω else 0) * (2 : ℝ) ^ (-(F.scale Y).gain s w e)
  expectedGain : ∀ᶠ Y in atTop,
    (1 - F.gainError Y) * ((F.scale Y).M * (F.scale Y).ell : ℝ) * F.h ≤
      (F.scale Y).middleGain
  symbolsMeasurable : ∀ m, Measurable (fun θ => F.a θ m)
  modelCoordinatesMeasurable : ∀ᶠ Y in atTop,
    ∀ s w z d j, Measurable (fun θ => (F.scale Y).modelName θ s w z d j)

/-- Paper: lem:truncation (Lemma A.12), inserting a proved recovery
cost into precisely the remaining measurable frame hypotheses. -/
theorem remainingFrameWithRecovery {Θ : Type*} [MeasurableSpace Θ]
    (F : FrameworkData Θ) (μ : Measure Θ) (h : RemainingFrameHypotheses F)
    (hrec : Tendsto (fun Y => (F.scale Y).reconstructionCost μ F.a /
      ((F.scale Y).M*(F.scale Y).ell:ℝ)) atTop (𝓝 0)) :
    F.MeasurableAssumptions μ Set.univ := by
  refine {
    unbounded := by simpa [FrameworkData.scalesFilter] using
      (inferInstance : (atTop : Filter ℝ).NeBot)
    h_pos := by simpa [FrameworkData.scalesFilter] using h.entropyPositive
    alphabetNames := by simpa [FrameworkData.scalesFilter] using h.trueNamesInAlphabet
    alphabet_card := by simpa [FrameworkData.scalesFilter] using h.alphabetCardBound
    alphabet_rate := by simpa [FrameworkData.scalesFilter] using h.alphabetRate
    D_tendsto := by simpa [FrameworkData.scalesFilter] using h.dilationTendsto
    ell_tendsto := by simpa [FrameworkData.scalesFilter] using h.lengthTendsto
    ellSmall := by simpa [FrameworkData.scalesFilter] using h.lengthSmall
    modulusSmall := by simpa [FrameworkData.scalesFilter] using h.modulusSmall
    errorZero := by simpa [FrameworkData.scalesFilter] using h.couplingErrorTendsto
    gainErrorZero := by simpa [FrameworkData.scalesFilter] using h.gainErrorTendsto
    laws := by simpa [FrameworkData.scalesFilter] using h.sourceLaws
    sourceUniform := by simpa [FrameworkData.scalesFilter] using h.sourceUniform
    modelFinite := by simpa [FrameworkData.scalesFilter] using h.modelEntropyFinite
    coupling := by simpa [FrameworkData.scalesFilter] using h.coupling
    remainderFinite := by simpa [FrameworkData.scalesFilter] using h.remainderFinite
    remainderSmall := by simpa [FrameworkData.scalesFilter] using h.remainderSmall
    modelAlphabet := by simpa [FrameworkData.scalesFilter] using h.modelNamesInAlphabet
    gain_nonneg := by simpa [FrameworkData.scalesFilter] using h.gainsNonnegative
    atomBound := by simpa [FrameworkData.scalesFilter] using h.atomBound
    gain := by simpa [FrameworkData.scalesFilter] using h.expectedGain
    symbolsMeasurable := by simpa [FrameworkData.scalesFilter] using h.symbolsMeasurable
    modelCoordinatesMeasurable := by simpa [FrameworkData.scalesFilter] using h.modelCoordinatesMeasurable
    reconstruct := by simpa [FrameworkData.scalesFilter] using hrec
  }

/-- Paper: lem:truncation (Lemma A.12), exact transport through the
original arithmetic marginal and the injective cube symbol code.
Only pointwise identification of the actual maps is assumed here. -/
theorem commonFrameRecoveryCostEq {q J : ℕ} (hJ : 0 < J)
    (R : FrameworkScale (CubeTheta q J)) (a : CubeTheta q J → ℕ → ℕ)
    (S : LambertDigits.Averages.Sample ℕ)
    (hp : ∀ s n, 0 ≤ R.p s n) (hs : ∀ s, HasSum (R.p s) 1)
    (hsource : imageMass R.mixedMass (fun z => R.source z.1 z.2) = samplesMass S)
    (U V : CubeTheta q J → ℕ → CommonCubeIndex R.D R.ell → Fin q → Fin J)
    (hU : ∀ θ z, R.mixedMass z ≠ 0 →
      R.reconstructedNames θ z = cubeArrayCode (U θ (R.source z.1 z.2)))
    (hV : ∀ θ z, R.mixedMass z ≠ 0 →
      R.trueNames a θ z = cubeArrayCode (V θ (R.source z.1 z.2))) :
    R.reconstructionCost (cubeThetaMeasure q J) a =
      ∫ θ, conditionalEntropyBit (samplesMass S) (U θ) (V θ)
        ∂cubeThetaMeasure q J := by
  have hmp : ∀ z, 0 ≤ R.mixedMass z := uniform_mixed_mass_nonneg R.p hp
  have hms : HasSum R.mixedMass 1 :=
    uniform_mixed_mass_has_sum (framework_modulus_pos _) R.p hp hs
  apply integral_congr_ae
  filter_upwards [] with θ
  have he := LambertDigits.Examples.Poisson.conditional_entropy_bit_congr_support R.mixedMass
    (R.reconstructedNames θ)
    (fun z => cubeArrayCode (U θ (R.source z.1 z.2)))
    (R.trueNames a θ)
    (fun z => cubeArrayCode (V θ (R.source z.1 z.2))) (hU θ) (hV θ)
  rw [he,conditional_entropy_bit_cube_array_code hmp hms]
  exact conditional_entropy_bit_source_law hms.summable
    (fun z => R.source z.1 z.2) S hsource (U θ) (V θ)

/-- Paper: lem:truncation (Lemma A.12), the full free itinerary-frame
consequence. The coefficient sequence, fractional moment order, padding and
moment scale remain free. The hypothesis on model names states literally
that they are the common truncated-point itineraries; no recovery, entropy
bound, normality or uniform-distribution conclusion is assumed. -/
theorem uniformDistributionOfCommonTruncation {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (σ : PisotSpectralData A β) (v : Fin q → ℤ) (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n:ℝ)| ≤ C*(n:ℝ)^e)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (J : ℕ) (hJ : 0 < J) (hgrid : admissibleGrid A J)
    (F : FrameworkData (CubeTheta q J))
    (ha : F.a = cubeFrameSymbols A J hJ (matrixSeriesPoint A β v u))
    (halphabet : F.alphabet = cubeFrameAlphabet A J hJ)
    (hentropy : F.h = Real.logb 2 β)
    (hrest : RemainingFrameHypotheses F)
    (H : ℝ → ℕ) (moment : ℝ → ℝ)
    (hmoment : ∀ᶠ Y : ℝ in atTop,
      ∀ d ∈ dilations (F.scale Y).D, ∀ j : ℤ, |(j:ℝ)| ≤ (F.scale Y).N Y →
        (∑ n ∈ LambertDigits.Arithmetic.Model.sample ((F.scale Y).N Y),
          LambertDigits.Arithmetic.Model.pointMass ((F.scale Y).N Y) (frameworkModulus (F.scale Y).D) n *
          |zeroExtendedCoefficient (fun k => (u k:ℝ))
            ((LambertDigits.Arithmetic.Model.coverIndex d n:ℤ)+j)|^η) ≤ moment Y)
    (hsmall : Tendsto (fun Y : ℝ => moment Y *
      (β^(-η*(H Y:ℝ))+σ.rho^(η*(H Y:ℝ)))) atTop (𝓝 0))
    (hcut : ∀ᶠ Y : ℝ in atTop, ∀ θ z, (F.scale Y).mixedMass z ≠ 0 →
      (F.scale Y).reconstructedNames θ z = cubeArrayCode
        (commonTruncatedCubeArray (integerMatrixEquiv A hA.det_ne_zero) β u
          (expandingPart A β v) (σ.stableProjection (intVectorCast v))
          (F.scale Y).D (F.scale Y).ell (H Y) J hJ θ
          ((F.scale Y).source z.1 z.2))) :
    HaarGeneric (matrixOrbit A (matrixSeriesPoint A β v u)) := by
  let E := integerMatrixEquiv A hA.det_ne_zero
  let ve := expandingPart A β v
  let w := σ.stableProjection (intVectorCast v)
  let B := σ.bound * ‖intVectorCast v‖
  let D := fun Y : ℝ => (F.scale Y).D
  let ell := fun Y : ℝ => (F.scale Y).ell
  let Q := fun Y : ℝ => frameworkModulus (D Y)
  let N := fun Y : ℝ => (D Y:ℝ)*Y
  have hB : 0 ≤ B := mul_nonneg σ.bound_nonneg (norm_nonneg _)
  have hv : E ve = β • ve := expandingPart_integerEquiv_eigen hA v
  have hdecay (j : ℕ) : ‖(E^j) w‖ ≤ B*σ.rho^j := by
    rw [← realMatrixOrbit_eq_integerEquiv]
    simpa only [B,mul_assoc,mul_left_comm,mul_comm] using
      σ.stableProjection_decay (intVectorCast v) j
  have hNlim : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hrest.dilationTendsto.eventually_ge_atTop 1,
      eventually_ge_atTop (0:ℝ)] with Y hDY hY
    dsimp [N,D]
    have hDr : (1:ℝ) ≤ (F.scale Y).D := by exact_mod_cast hDY
    nlinarith
  have hmod : Tendsto (fun Y : ℝ => (Q Y:ℝ)/N Y) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hrest.modulusSmall
    · filter_upwards [hNlim.eventually_gt_atTop 0] with Y hNY
      exact div_nonneg (Nat.cast_nonneg _) hNY.le
    · filter_upwards [hNlim.eventually_gt_atTop 0] with Y hNY
      exact div_le_div_of_nonneg_right (by
        dsimp [Q,D]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)) hNY.le
  obtain ⟨rate,hrate,hrecovery⟩ := commonTruncationRecoveryAtRealScales
    E hA.1 hη hη1 hB σ.rho_pos σ.rho_lt_one hv w u hpoly hdecay
    D ell H Q moment hrest.dilationTendsto hrest.lengthSmall
    (fun Y => framework_modulus_pos _) hmod hmoment hsmall J hJ
  have hsourceValid : ∀ᶠ Y : ℝ in atTop, 2*(Q Y:ℝ) ≤ N Y := by
    filter_upwards [hmod.eventually_le_const (by norm_num : (0:ℝ)<1/2),
      hNlim.eventually_gt_atTop 0] with Y hQY hNY
    have hh := (div_le_iff₀ hNY).mp hQY
    linarith
  have hcost : ∀ᶠ Y : ℝ in atTop,
      (F.scale Y).reconstructionCost (cubeThetaMeasure q J) F.a =
        ∫ θ, conditionalEntropyBit (samplesMass (commonArithmeticSample (N Y) (Q Y)))
          (commonTruncatedCubeArray E β u ve w (D Y) (ell Y) (H Y) J hJ θ)
          (commonFullCubeArray E β u ve w (D Y) (ell Y) J hJ θ)
          ∂cubeThetaMeasure q J := by
    filter_upwards [hsourceValid,hrest.sourceLaws,hrest.sourceUniform,hcut]
      with Y hvalid hlaws hsource hcutY
    let R := F.scale Y
    let S := commonArithmeticSample (N Y) (Q Y)
    have hS := commonArithmeticSampleExact (framework_modulus_pos (D Y)) hvalid
    have hmarg := LambertDigits.Normality.Divergence.Pisot.image_mass_residue_classes_mixture
      (N Y) (framework_modulus_pos (D Y)) R.p (fun s => (hlaws s).1)
      (fun s => (hlaws s).2) R.source (fun s => funext (hsource s))
    have hproben : LambertDigits.Arithmetic.Model.pointMass (N Y) (Q Y) = samplesMass S := by
      funext n
      rw [samplesMass,show S.s = LambertDigits.Arithmetic.Model.sample (N Y) from hS.1,
        show S.w = LambertDigits.Arithmetic.Model.pointMass (N Y) (Q Y) from hS.2]
      by_cases hn : n ∈ LambertDigits.Arithmetic.Model.sample (N Y)
      · rw [if_pos hn]
      · simp only [LambertDigits.Arithmetic.Model.pointMass,hn,if_false]
    have hsourceS : imageMass R.mixedMass (fun z => R.source z.1 z.2) = samplesMass S :=
      hmarg.trans hproben
    apply commonFrameRecoveryCostEq hJ R F.a S
      (fun s => (hlaws s).1) (fun s => (hlaws s).2) hsourceS
    · exact hcutY
    · intro θ z hz
      funext d k
      rw [ha]
      change cubeSymbolCode (cubeLabel J hJ θ.val
        (matrixOrbit A (matrixSeriesPoint A β v u)
          (LambertDigits.Arithmetic.Model.coverIndex d.val (R.source z.1 z.2)+k.val))) = _
      apply congrArg cubeSymbolCode
      exact (commonFullCubeArrayIsOrbit hA σ v u hpoly
        (D Y) (ell Y) J hJ θ (R.source z.1 z.2) (d,k)).symm
  have hrec : Tendsto (fun Y => (F.scale Y).reconstructionCost
      (cubeThetaMeasure q J) F.a / ((F.scale Y).M*(F.scale Y).ell:ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hrate
    · filter_upwards [hcost] with Y hcostY
      rw [hcostY]
      apply div_nonneg ?_ (by positivity)
      exact integral_nonneg (fun θ => LambertDigits.Examples.Poisson.sample_conditional_entropy_nonneg
        (commonArithmeticSample (N Y) (Q Y)) _ _)
    · filter_upwards [hcost,hrecovery,
        hrest.dilationTendsto.eventually_gt_atTop 0,
        hrest.lengthTendsto.eventually_gt_atTop 0] with Y hcostY hbound hDY hellY
      have hM : 0 < (dilations (D Y)).card := by
        apply card_pos.mpr
        exact ⟨D Y,mem_Ioc.mpr
          ⟨Nat.div_lt_self hDY (by decide : 1<(2:ℕ)),le_rfl⟩⟩
      have hMr : (0:ℝ) < (dilations (D Y)).card := by exact_mod_cast hM
      have hellr : (0:ℝ) < ell Y := by exact_mod_cast hellY
      rw [hcostY]
      change _ / (((dilations (D Y)).card:ℝ)*(ell Y:ℝ)) ≤ rate Y
      apply (div_le_iff₀ (mul_pos hMr hellr)).mpr
      rw [mul_comm]
      exact hbound.1
  apply LambertDigits.Entropy.haarGeneric_of_cubeFrame hA
  exact ⟨J,hJ,hgrid,F,ha,halphabet,hentropy,
    remainingFrameWithRecovery F (cubeThetaMeasure q J) hrest hrec⟩

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.remainingFrameWithRecovery
#print axioms LambertDigits.Foundations.Analytic.remainingFrameWithRecovery
#check @LambertDigits.Foundations.Analytic.commonFrameRecoveryCostEq
#print axioms LambertDigits.Foundations.Analytic.commonFrameRecoveryCostEq
#check @LambertDigits.Foundations.Analytic.uniformDistributionOfCommonTruncation
#print axioms LambertDigits.Foundations.Analytic.uniformDistributionOfCommonTruncation
