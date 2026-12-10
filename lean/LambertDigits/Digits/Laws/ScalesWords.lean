import LambertDigits.Digits.Laws.ScalesNormality

/-!
# Actual dyadic word frequencies on the original good scale set

The word is always `wordAt`. Both the interface weight 1/Y
and the exact reciprocal-cardinality normalization converge to the same
atomless circle-model cylinder mass. All lengths use the same given set.
-/

open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical

namespace LambertDigits.Digits.Laws

noncomputable section

def scaleWordFrequency (B R : ℕ) (α : ℝ) (v : ℕ) (Y : ℝ) : ℝ :=
  (((scalePositions Y).filter
    (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B R α m = v)).card : ℝ) / Y

def uniformScaleWordFrequency (B R : ℕ) (α : ℝ) (v : ℕ) (Y : ℝ) : ℝ :=
  (((scalePositions Y).filter
    (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B R α m = v)).card : ℝ) /
      ((scalePositions Y).card : ℝ)

theorem scaleCircleEmpirical_apply_word {B : ℕ} (hB : 0 < B)
    (R v : ℕ) (α : ℝ) {Y : ℝ} (hY : 0 < Y) :
    (scaleCircleEmpirical B α Y
      (circleCylinder ((v : ℝ) / (B : ℝ) ^ R)
        (((v : ℝ) + 1) / (B : ℝ) ^ R)) : ℝ) =
      scaleWordFrequency B R α v Y := by
  rw [scaleCircleEmpirical, weightedCircleEmpirical_apply_word hB]
  simp only [sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    scaleCircleWeight_coe hY, scaleWordFrequency, div_eq_mul_inv, one_mul]

theorem uniformScaleCircleEmpirical_apply_word {B : ℕ} (hB : 0 < B)
    (R v : ℕ) (α : ℝ) {Y : ℝ} (hY : 1 ≤ Y) :
    (uniformScaleCircleEmpirical B α Y
      (circleCylinder ((v : ℝ) / (B : ℝ) ^ R)
        (((v : ℝ) + 1) / (B : ℝ) ^ R)) : ℝ) =
      uniformScaleWordFrequency B R α v Y := by
  change ((uniformScaleCircleEmpirical B α Y).toFiniteMeasure
    (circleCylinder ((v : ℝ) / (B : ℝ) ^ R)
      (((v : ℝ) + 1) / (B : ℝ) ^ R)) : ℝ) = _
  rw [uniformScaleCircleEmpirical_eq B α hY,
    weightedCircleEmpirical_apply_word hB]
  simp only [sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_inv, uniformScaleWordFrequency, div_eq_mul_inv]

/-- Portmanteau gives the actual 1/Y word counts, with no boundary assumption left implicit. -/
theorem scaleWordFrequency_tendsto_of_realLaw {B : ℕ} (hB : 0 < B)
    (α : ℝ) (𝒴 : Set ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1)
    (h : Tendsto (scaleCircleEmpirical B α) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (finiteCirclePush μ))) (R v : ℕ) :
    Tendsto (scaleWordFrequency B R α v) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (μ.real (Set.Ico ((v : ℝ) / (B : ℝ) ^ R)
        (((v : ℝ) + 1) / (B : ℝ) ^ R)))) := by
  letI : NullSingletonClass (finiteCirclePush μ : Measure UnitAddCircle) := by
    simpa only [toMeasure_finiteCirclePush] using circlePush_nullSingletonClass μ hs
  have hc := circleCylinder_tendsto h ((v : ℝ) / (B : ℝ) ^ R)
    (((v : ℝ) + 1) / (B : ℝ) ^ R)
  have hr := NNReal.continuous_coe.tendsto _ |>.comp hc
  rw [finiteCirclePush_circleCylinder_real μ hs] at hr
  apply hr.congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY
  exact scaleCircleEmpirical_apply_word hB R v α hY

/-- The genuinely uniform sampled word frequencies have the same cylinder limit. -/
theorem uniformScaleWordFrequency_tendsto_of_realLaw {B : ℕ} (hB : 0 < B)
    (α : ℝ) (𝒴 : Set ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1)
    (h : Tendsto (uniformScaleCircleEmpirical B α) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (probabilityCirclePush μ))) (R v : ℕ) :
    Tendsto (uniformScaleWordFrequency B R α v) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (μ.real (Set.Ico ((v : ℝ) / (B : ℝ) ^ R)
        (((v : ℝ) + 1) / (B : ℝ) ^ R)))) := by
  letI : NullSingletonClass (finiteCirclePush μ : Measure UnitAddCircle) := by
    simpa only [toMeasure_finiteCirclePush] using circlePush_nullSingletonClass μ hs
  have hf := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp h
  rw [probabilityCirclePush_toFiniteMeasure] at hf
  have hc := circleCylinder_tendsto hf ((v : ℝ) / (B : ℝ) ^ R)
    (((v : ℝ) + 1) / (B : ℝ) ^ R)
  have hr := NNReal.continuous_coe.tendsto _ |>.comp hc
  rw [finiteCirclePush_circleCylinder_real μ hs] at hr
  apply hr.congr'
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY
  exact uniformScaleCircleEmpirical_apply_word hB R v α hY

/-- Every unmarked word on the exact given hitting-law scale set, in both normalizations. -/
theorem qTwo_scale_word_frequencies_on (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonMinus R θ))) (R v : ℕ) :
    Tendsto (scaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
    Tendsto (uniformScaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) :=
  ⟨scaleWordFrequency_tendsto_of_realLaw (by decide : 0 < 2) qTwo 𝒴 unmarkedCircleLaw
      unmarkedCircleLaw_canonical_ae (qTwo_scale_circle_limit_on 𝒴 hT) R v,
    uniformScaleWordFrequency_tendsto_of_realLaw (by decide : 0 < 2) qTwo 𝒴 unmarkedCircleLaw
      unmarkedCircleLaw_canonical_ae (qTwo_uniform_scale_circle_limit_on 𝒴 hT) R v⟩

/-- Every E(2) word on the exact given hitting-law scale set, in both normalizations. -/
theorem erdosBorwein_two_scale_word_frequencies_on {π : MarkDensity}
    (hπ : marksDensities π) (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonTau π R θ))) (R v : ℕ) :
    Tendsto (scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
      (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) ∧
    Tendsto (uniformScaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
      (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) :=
  ⟨scaleWordFrequency_tendsto_of_realLaw (by decide : 0 < 2)
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) 𝒴 (tauCircleLaw π hπ)
      (tauCircleLaw_canonical_ae π hπ) (erdosBorwein_two_scale_circle_limit_on hπ 𝒴 hT) R v,
    uniformScaleWordFrequency_tendsto_of_realLaw (by decide : 0 < 2)
      (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) 𝒴 (tauCircleLaw π hπ)
      (tauCircleLaw_canonical_ae π hπ)
      (erdosBorwein_two_uniform_scale_circle_limit_on hπ 𝒴 hT) R v⟩

/-- One original nonvacuous good set works for every unmarked word. -/
theorem qTwo_scale_word_laws (hT : hitLawMinusScales) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧ NeBot (atTop ⊓ 𝓟 𝒴) ∧
      ∀ R v : ℕ, v < 2 ^ R →
        Tendsto (scaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        Tendsto (uniformScaleWordFrequency 2 R qTwo v) (atTop ⊓ 𝓟 𝒴)
          (𝓝 (unmarkedCircleLaw.real (binaryWordInterval R v))) ∧
        binaryParityLower ^ R ≤ unmarkedCircleLaw.real (binaryWordInterval R v) ∧
        unmarkedCircleLaw.real (binaryWordInterval R v) ≤ binaryParityUpper ^ R := by
  obtain ⟨𝒴, h𝒴, htests⟩ := hT
  refine ⟨𝒴, h𝒴, h𝒴.neBot, ?_⟩
  intro R v hv
  exact ⟨(qTwo_scale_word_frequencies_on 𝒴 htests R v).1,
    (qTwo_scale_word_frequencies_on 𝒴 htests R v).2,
    unmarkedCircleLaw_Ico_bounds R v hv⟩

/-- One original nonvacuous good set works for every marked word. -/
theorem erdosBorwein_two_scale_word_laws {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauScales π) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧ NeBot (atTop ⊓ 𝓟 𝒴) ∧
      ∀ R v : ℕ, v < 2 ^ R →
        Tendsto (scaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) ∧
        Tendsto (uniformScaleWordFrequency 2 R (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) v)
          (atTop ⊓ 𝓟 𝒴) (𝓝 ((tauCircleLaw π hπ).real (binaryWordInterval R v))) ∧
        binaryParityLower ^ R ≤ (tauCircleLaw π hπ).real (binaryWordInterval R v) ∧
        (tauCircleLaw π hπ).real (binaryWordInterval R v) ≤ binaryParityUpper ^ R := by
  obtain ⟨𝒴, h𝒴, htests⟩ := hT
  refine ⟨𝒴, h𝒴, h𝒴.neBot, ?_⟩
  intro R v hv
  exact ⟨(erdosBorwein_two_scale_word_frequencies_on hπ 𝒴 htests R v).1,
    (erdosBorwein_two_scale_word_frequencies_on hπ 𝒴 htests R v).2,
    tauCircleLaw_Ico_bounds π hπ R v hv⟩

end
end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.scaleWordFrequency_tendsto_of_realLaw
#print axioms LambertDigits.Digits.Laws.uniformScaleWordFrequency_tendsto_of_realLaw
#print axioms LambertDigits.Digits.Laws.qTwo_scale_word_laws
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_scale_word_laws
