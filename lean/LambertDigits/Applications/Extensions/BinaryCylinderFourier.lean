import LambertDigits.Digits.Laws.ReflectionIntervals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Binary cylinders distinguish different Fourier coefficients

 a direct finite-cylinder measure argument using the original laws. It uses the existing uniform
word-code approximation of a Fourier character. No atomlessness is
needed for the separation argument.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

namespace LambertDigits.Applications.Extensions
open LambertDigits.Digits.Laws

def binaryCircleCode (R : ℕ) (z : UnitAddCircle) : ℕ :=
  LambertDigits.Digits.Laws.wordCode 2 R (circleRep z)

@[fun_prop] theorem binaryCircleCodeMeasurable (R : ℕ) :
    Measurable (binaryCircleCode R) := by
  unfold binaryCircleCode LambertDigits.Digits.Laws.wordCode
  exact (((measurable_const.mul (measurable_fract.comp measurable_circleRep))).nat_floor)

theorem binaryCircleCodeLt (R : ℕ) (z : UnitAddCircle) :
    binaryCircleCode R z < 2^R :=
  LambertDigits.Digits.Laws.wordCode_lt (by decide : 0 < (2 : ℕ)) R (circleRep z)

theorem binaryCircleCodeFiber (R v : ℕ) :
    (binaryCircleCode R) ⁻¹' ({v} : Set ℕ) =
      circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R) := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, binaryCircleCode]
  rw [LambertDigits.Digits.Laws.wordCode_eq_iff_fract_mem (by decide : 0 < (2 : ℕ)),
    Int.fract_eq_self.mpr (circleRep_mem z)]
  rfl

theorem binaryCircleCodeMapEq (μ ν : Measure UnitAddCircle) (R : ℕ)
    (hword : ∀ v : ℕ, v < 2^R →
      μ (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R)) =
      ν (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R))) :
    μ.map (binaryCircleCode R) = ν.map (binaryCircleCode R) := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (binaryCircleCodeMeasurable R) (measurableSet_singleton v),
    Measure.map_apply (binaryCircleCodeMeasurable R) (measurableSet_singleton v)]
  by_cases hv : v < 2^R
  · rw [binaryCircleCodeFiber]
    exact hword v hv
  · have he : (binaryCircleCode R) ⁻¹' ({v} : Set ℕ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hz' : binaryCircleCode R z = v := hz
      have hlt := binaryCircleCodeLt R z
      rw [hz'] at hlt
      exact hv hlt
    simp only [he, measure_empty]

def binaryCircleGridPhase (R : ℕ) (k : ℤ) (z : UnitAddCircle) : ℂ :=
  phaseChar ((k : ℝ) * ((binaryCircleCode R z : ℝ) / (2 : ℝ)^R))

theorem binaryCircleGridPhaseMeasurable (R : ℕ) (k : ℤ) :
    Measurable (binaryCircleGridPhase R k) :=
  (measurable_of_countable (fun v : ℕ =>
    phaseChar ((k : ℝ) * ((v : ℝ) / (2 : ℝ)^R)))).comp
      (binaryCircleCodeMeasurable R)

theorem binaryCircleGridPhaseIntegrable (μ : Measure UnitAddCircle)
    [IsFiniteMeasure μ] (R : ℕ) (k : ℤ) :
    Integrable (binaryCircleGridPhase R k) μ :=
  (integrable_const (1 : ℝ)).mono'
    (binaryCircleGridPhaseMeasurable R k).aestronglyMeasurable
    (Eventually.of_forall (fun z => by simp [binaryCircleGridPhase, norm_phaseChar]))

theorem binaryCircleGridIntegralEq (μ ν : Measure UnitAddCircle) (R : ℕ) (k : ℤ)
    (hword : ∀ v : ℕ, v < 2^R →
      μ (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R)) =
      ν (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R))) :
    (∫ z, binaryCircleGridPhase R k z ∂μ) =
      ∫ z, binaryCircleGridPhase R k z ∂ν := by
  let F : ℕ → ℂ := fun v => phaseChar ((k : ℝ) * ((v : ℝ) / (2 : ℝ)^R))
  have hF : Measurable F := measurable_of_countable F
  change (∫ z, F (binaryCircleCode R z) ∂μ) =
    ∫ z, F (binaryCircleCode R z) ∂ν
  calc
    _ = ∫ v, F v ∂μ.map (binaryCircleCode R) :=
      (integral_map (binaryCircleCodeMeasurable R).aemeasurable
        hF.aestronglyMeasurable).symm
    _ = ∫ v, F v ∂ν.map (binaryCircleCode R) := by
      rw [binaryCircleCodeMapEq μ ν R hword]
    _ = _ := integral_map (binaryCircleCodeMeasurable R).aemeasurable
      hF.aestronglyMeasurable

theorem binaryCircleFourierGridError (μ : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] (R : ℕ) (k : ℤ) :
    ‖circleFourier μ k - ∫ z, binaryCircleGridPhase R k z ∂μ‖ ≤
      2 * Real.pi * |(k : ℝ)| / (2 : ℝ)^R := by
  have hphase : Integrable (circlePhase k) μ :=
    (integrable_const (1 : ℝ)).mono'
      (continuous_circlePhase k).measurable.aestronglyMeasurable
      (Eventually.of_forall (fun z => by simp only [norm_circlePhase, le_refl]))
  rw [circleFourier, ← integral_sub hphase (binaryCircleGridPhaseIntegrable μ R k)]
  have he := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun z => circlePhase k z - binaryCircleGridPhase R k z)
    (C := 2 * Real.pi * |(k : ℝ)| / (2 : ℝ)^R)
    (Eventually.of_forall (fun z : UnitAddCircle => by
      simpa only [circlePhase, binaryCircleGridPhase, binaryCircleCode,
        Nat.cast_ofNat,
        Int.fract_eq_self.mpr (circleRep_mem z)] using
        LambertDigits.Digits.Laws.norm_phaseChar_wordCode_sub_le
          (by decide : 0 < (2 : ℕ)) R (k : ℝ) (circleRep z)))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using he

theorem binaryCircleGridIntegralTendsto (μ : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] (k : ℤ) :
    Tendsto (fun R : ℕ => ∫ z, binaryCircleGridPhase R k z ∂μ)
      atTop (𝓝 (circleFourier μ k)) := by
  have he : Tendsto (fun R : ℕ => 2 * Real.pi * |(k : ℝ)| / (2 : ℝ)^R)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with R hR
  rw [dist_eq_norm, norm_sub_rev]
  exact (binaryCircleFourierGridError μ R k).trans_lt hR

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the elementary
cylinder-determination step needed for the final Fourier contradiction. -/
theorem circleFourierEqOfBinaryCylinders (μ ν : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hword : ∀ R v : ℕ, v < 2^R →
      μ (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R)) =
      ν (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R)))
    (k : ℤ) : circleFourier μ k = circleFourier ν k := by
  have he : (fun R : ℕ => ∫ z, binaryCircleGridPhase R k z ∂μ) =
      (fun R : ℕ => ∫ z, binaryCircleGridPhase R k z ∂ν) :=
    funext (fun R => binaryCircleGridIntegralEq μ ν R k (hword R))
  have hν := binaryCircleGridIntegralTendsto ν k
  rw [← he] at hν
  exact tendsto_nhds_unique (binaryCircleGridIntegralTendsto μ k) hν

theorem circleCylinderUnit : circleCylinder 0 1 = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  exact circleRep_mem z

/-- Paper: prop:carry-phase-d4 (Proposition D.2), one genuinely
different Fourier coefficient supplies a nonempty finite binary word
whose actual probabilities differ. -/
theorem existsBinaryCylinderNeOfFourierNe (μ ν : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℤ)
    (hk : circleFourier μ k ≠ circleFourier ν k) :
    ∃ R v : ℕ, 0 < R ∧ v < 2^R ∧
      μ (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R)) ≠
      ν (circleCylinder ((v : ℝ) / (2 : ℝ)^R) (((v : ℝ) + 1) / (2 : ℝ)^R)) := by
  by_contra hn
  push_neg at hn
  apply hk
  apply circleFourierEqOfBinaryCylinders μ ν
  intro R v hv
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have hv0 : v = 0 := by norm_num at hv; omega
    subst v
    simp only [Nat.cast_zero, pow_zero, zero_div, zero_add, div_one,
      circleCylinderUnit, measure_univ]
  · exact hn R v hR hv

end LambertDigits.Applications.Extensions
