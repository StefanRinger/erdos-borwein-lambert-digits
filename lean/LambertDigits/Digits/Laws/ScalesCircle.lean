import LambertDigits.Digits.Laws.ScalesFourier
import LambertDigits.Digits.Laws.WordEndpoints
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The circle law on the exact good scale set

Both normalizations are explicit: `scaleCircleEmpirical` uses weight 1/Y,
as in the hitting interface; `uniformScaleCircleEmpirical` is an actual
probability measure and uses weight 1/card(Y,2Y] whenever Y≥1.
The latter is defined on all smaller scales by Mathlib's normalization
convention, which chooses a point mass if the finite measure is zero.
-/

open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical

namespace LambertDigits.Digits.Laws

noncomputable section

def scalePositions (Y : ℝ) : Finset ℕ := Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊

def scaleCircleWeight (Y : ℝ) : ℝ≥0 := Real.toNNReal (1 / Y)

theorem scaleCircleWeight_coe {Y : ℝ} (hY : 0 < Y) :
    (scaleCircleWeight Y : ℝ) = 1 / Y := by
  rw [scaleCircleWeight, Real.coe_toNNReal]
  positivity

/-- The finite measure with the exact normalization of the hitting-law interface. -/
def scaleCircleEmpirical (B : ℕ) (α : ℝ) (Y : ℝ) : FiniteMeasure UnitAddCircle :=
  weightedCircleEmpirical B α (scalePositions Y) (fun _ => scaleCircleWeight Y)

theorem circleFourier_scaleCircleEmpirical (B : ℕ) (α : ℝ)
    {Y : ℝ} (hY : 0 < Y) (k : ℤ) :
    circleFourier (scaleCircleEmpirical B α Y) k =
      scaleMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))) Y := by
  rw [scaleCircleEmpirical, circleFourier_weightedCircleEmpirical]
  unfold scalePositions scaleMean
  rw [sum_div]
  apply sum_congr rfl
  intro m hm
  rw [scaleCircleWeight_coe hY]
  push_cast
  ring

theorem scalePositions_card_pos {Y : ℝ} (hY : 1 ≤ Y) :
    0 < (scalePositions Y).card := by
  apply card_pos.mpr
  refine ⟨⌊Y⌋₊ + 1, ?_⟩
  apply mem_Ioc.mpr
  refine ⟨by omega, Nat.le_floor ?_⟩
  have hfloor := Nat.floor_le (by linarith : 0 ≤ Y)
  push_cast
  linarith

theorem scaleCircleEmpirical_mass (B : ℕ) (α : ℝ) (Y : ℝ) :
    (scaleCircleEmpirical B α Y).mass =
      ((scalePositions Y).card : ℝ≥0) * scaleCircleWeight Y := by
  unfold FiniteMeasure.mass scaleCircleEmpirical
  rw [weightedCircleEmpirical_apply]
  simp only [Set.mem_univ, ite_true, sum_const, nsmul_eq_mul]

theorem scaleCircleEmpirical_ne_zero (B : ℕ) (α : ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) : scaleCircleEmpirical B α Y ≠ 0 := by
  apply (FiniteMeasure.mass_nonzero_iff _).mp
  rw [scaleCircleEmpirical_mass]
  apply mul_ne_zero
  · exact_mod_cast (scalePositions_card_pos hY).ne'
  · have hpos : 0 < (scaleCircleWeight Y : ℝ) := by
      rw [scaleCircleWeight_coe (by linarith)]
      positivity
    exact_mod_cast hpos.ne'

/-- Genuine uniform empirical probability measure; no asymptotic normalization is hidden. -/
def uniformScaleCircleEmpirical (B : ℕ) (α : ℝ) (Y : ℝ) :
    ProbabilityMeasure UnitAddCircle := (scaleCircleEmpirical B α Y).normalize

/-- On every Y≥1, each sampled position has exactly reciprocal-cardinality weight. -/
theorem uniformScaleCircleEmpirical_eq (B : ℕ) (α : ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (uniformScaleCircleEmpirical B α Y).toFiniteMeasure =
      weightedCircleEmpirical B α (scalePositions Y)
        (fun _ => ((scalePositions Y).card : ℝ≥0)⁻¹) := by
  rw [uniformScaleCircleEmpirical,
    FiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero
      (scaleCircleEmpirical B α Y) (scaleCircleEmpirical_ne_zero B α hY)]
  rw [scaleCircleEmpirical_mass]
  unfold scaleCircleEmpirical weightedCircleEmpirical
  rw [smul_sum]
  apply sum_congr rfl
  intro m hm
  rw [← smul_assoc]
  congr 1
  change (((scalePositions Y).card : ℝ≥0) * scaleCircleWeight Y)⁻¹ *
    scaleCircleWeight Y = ((scalePositions Y).card : ℝ≥0)⁻¹
  have hw : scaleCircleWeight Y ≠ 0 := by
    have hpos : 0 < (scaleCircleWeight Y : ℝ) := by
      rw [scaleCircleWeight_coe (by linarith)]
      positivity
    exact_mod_cast hpos.ne'
  rw [mul_inv_rev]
  field_simp

/-- Probability-measure version of the already constructed actual circle law. -/
def probabilityCirclePush (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ProbabilityMeasure UnitAddCircle := ⟨circlePush μ, inferInstance⟩

@[simp] theorem probabilityCirclePush_toFiniteMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    (probabilityCirclePush μ).toFiniteMeasure = finiteCirclePush μ := rfl

theorem finiteCirclePush_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    finiteCirclePush μ ≠ 0 :=
  (probabilityCirclePush μ).toFiniteMeasure_nonzero

@[simp] theorem finiteCirclePush_normalize (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (finiteCirclePush μ).normalize = probabilityCirclePush μ :=
  ProbabilityMeasure.toFiniteMeasure_normalize_eq_self (probabilityCirclePush μ)

/-- Abstract scale Fourier transfer for the 1/Y-normalized finite measures. -/
theorem scaleCircleEmpirical_tendsto_of_fourier (B : ℕ) (α : ℝ) (𝒴 : Set ℝ)
    {ν : FiniteMeasure UnitAddCircle}
    (h : ∀ k : ℤ,
      Tendsto (scaleMean (fun m => phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α))))
        (atTop ⊓ 𝓟 𝒴) (𝓝 (circleFourier ν k))) :
    Tendsto (scaleCircleEmpirical B α) (atTop ⊓ 𝓟 𝒴) (𝓝 ν) := by
  apply finiteMeasure_tendsto_of_circleFourier
  intro k
  apply (h k).congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY
  exact (circleFourier_scaleCircleEmpirical B α hY k).symm

/-- Theorem, unmarked, preserving the given scale set exactly.
-/
theorem qTwo_scale_circle_limit_on (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonMinus R θ))) :
    Tendsto (scaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (finiteCirclePush unmarkedCircleLaw)) := by
  apply scaleCircleEmpirical_tendsto_of_fourier
  intro k
  rw [circleFourier_finiteCirclePush, unmarkedCircleLaw_fourier]
  exact qTwo_fourier_scale_limit_on 𝒴 hT k

/-- Theorem, marked, preserving the given scale set exactly.
-/
theorem erdosBorwein_two_scale_circle_limit_on {π : MarkDensity}
    (hπ : marksDensities π) (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonTau π R θ))) :
    Tendsto (scaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
      (atTop ⊓ 𝓟 𝒴) (𝓝 (finiteCirclePush (tauCircleLaw π hπ))) := by
  apply scaleCircleEmpirical_tendsto_of_fourier
  intro k
  rw [circleFourier_finiteCirclePush, tauCircleLaw_fourier]
  exact erdosBorwein_two_fourier_scale_limit_on hπ 𝒴 hT k

theorem qTwo_uniform_scale_circle_limit_on (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → ℝ,
      Tendsto (scaleMean (testMinus R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonMinus R θ))) :
    Tendsto (uniformScaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (probabilityCirclePush unmarkedCircleLaw)) := by
  unfold uniformScaleCircleEmpirical
  rw [← finiteCirclePush_normalize]
  exact FiniteMeasure.tendsto_normalize_of_tendsto (qTwo_scale_circle_limit_on 𝒴 hT)
    (finiteCirclePush_ne_zero unmarkedCircleLaw)

theorem erdosBorwein_two_uniform_scale_circle_limit_on {π : MarkDensity}
    (hπ : marksDensities π) (𝒴 : Set ℝ)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (poissonTau π R θ))) :
    Tendsto (uniformScaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
      (atTop ⊓ 𝓟 𝒴) (𝓝 (probabilityCirclePush (tauCircleLaw π hπ))) := by
  unfold uniformScaleCircleEmpirical
  rw [← finiteCirclePush_normalize]
  exact FiniteMeasure.tendsto_normalize_of_tendsto
    (erdosBorwein_two_scale_circle_limit_on hπ 𝒴 hT)
    (finiteCirclePush_ne_zero (tauCircleLaw π hπ))

/-- A single original witness set works for both empirical normalizations. -/
theorem qTwo_scale_circle_limits (hT : hitLawMinusScales) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
      Tendsto (scaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (finiteCirclePush unmarkedCircleLaw)) ∧
      Tendsto (uniformScaleCircleEmpirical 2 qTwo) (atTop ⊓ 𝓟 𝒴)
        (𝓝 (probabilityCirclePush unmarkedCircleLaw)) := by
  obtain ⟨𝒴, h𝒴, htests⟩ := hT
  exact ⟨𝒴, h𝒴, qTwo_scale_circle_limit_on 𝒴 htests,
    qTwo_uniform_scale_circle_limit_on 𝒴 htests⟩

theorem erdosBorwein_two_scale_circle_limits {π : MarkDensity}
    (hπ : marksDensities π) (hT : hitLawTauScales π) :
    ∃ 𝒴 : Set ℝ, LogFullScaleSet 𝒴 ∧
      Tendsto (scaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 𝒴) (𝓝 (finiteCirclePush (tauCircleLaw π hπ))) ∧
      Tendsto (uniformScaleCircleEmpirical 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
        (atTop ⊓ 𝓟 𝒴) (𝓝 (probabilityCirclePush (tauCircleLaw π hπ))) := by
  obtain ⟨𝒴, h𝒴, htests⟩ := hT
  exact ⟨𝒴, h𝒴, erdosBorwein_two_scale_circle_limit_on hπ 𝒴 htests,
    erdosBorwein_two_uniform_scale_circle_limit_on hπ 𝒴 htests⟩

end
end LambertDigits.Digits.Laws

#print axioms LambertDigits.Digits.Laws.uniformScaleCircleEmpirical_eq
#print axioms LambertDigits.Digits.Laws.qTwo_scale_circle_limit_on
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_scale_circle_limit_on
#print axioms LambertDigits.Digits.Laws.qTwo_uniform_scale_circle_limit_on
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_uniform_scale_circle_limit_on
#print axioms LambertDigits.Digits.Laws.qTwo_scale_circle_limits
#print axioms LambertDigits.Digits.Laws.erdosBorwein_two_scale_circle_limits
