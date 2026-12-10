import LambertDigits.Foundations.Canonical.Binary.ProxyFullSupport
import LambertDigits.Digits.Laws.ReflectionWords

/-! # Positive masses for the actual signed proxy circle laws

Only the model is used here. Every sign and word cylinder is the unchanged
one from the arithmetic natural-frequency laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open MeasureTheory.Measure
open scoped Topology NNReal ENNReal BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Digits.Laws LambertDigits.Binary

/-- Paper  lem:res-full-support (Lemma 3.7), reflection preserves full support.
Adapted from LambertDigits.Partial.originalSignedCircleMeasureOpenPos.
-/
theorem signedCircleLawOpenPos (α : ℝ) (μ : FiniteMeasure UnitAddCircle)
    [IsOpenPosMeasure (μ : Measure UnitAddCircle)] :
    IsOpenPosMeasure (signedCircleLaw α μ : Measure UnitAddCircle) := by
  by_cases hα : 0 ≤ α
  · rw [signedCircleLaw, if_pos hα]
    infer_instance
  · rw [signedCircleLaw, if_neg hα, reflectedCircleLaw,
      FiniteMeasure.toMeasure_map]
    exact (continuous_neg : Continuous (Neg.neg : UnitAddCircle → UnitAddCircle)).isOpenPosMeasure_map
      (μ := (μ : Measure UnitAddCircle)) neg_surjective

/-- Paper  lem:res-full-support (Lemma 3.7), every valid word cylinder has
positive mass under any full-support finite circle measure.
Adapted from LambertDigits.Partial.originalNaturalWordMassPositive.
-/
theorem circleWordMassPositive (μ : FiniteMeasure UnitAddCircle)
    [IsOpenPosMeasure (μ : Measure UnitAddCircle)] {B : ℕ} (hB : 0 < B)
    (L v : ℕ) (hv : v < B ^ L) :
    0 < ((μ (circleCylinder ((v : ℝ) / (B : ℝ) ^ L)
      (((v : ℝ) + 1) / (B : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hden : (0 : ℝ) < (B : ℝ) ^ L := pow_pos hBreal L
  have hlow : (0 : ℝ) ≤ (v : ℝ) / (B : ℝ) ^ L := by positivity
  have hgap : (v : ℝ) / (B : ℝ) ^ L < ((v : ℝ) + 1) / (B : ℝ) ^ L :=
    div_lt_div_of_pos_right (by linarith) hden
  have hupp : ((v : ℝ) + 1) / (B : ℝ) ^ L ≤ 1 := by
    apply (div_le_one hden).mpr
    exact_mod_cast (by omega : v + 1 ≤ B ^ L)
  have hpos := LambertDigits.Binary.circleCylinder_pos_of_isOpenPosMeasure
    (μ : Measure UnitAddCircle) hlow hgap hupp
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- Paper  lem:res-full-support (Lemma 3.7) and thm:res-general
(Theorem 3.11), full support of the actual general model after sign reflection.
-/
theorem proxySignedCircleOpenPos {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) (α : ℝ) :
    IsOpenPosMeasure
      (signedCircleLaw α (proxyCircleLaw (r := r) d ψ) : Measure UnitAddCircle) := by
  letI : IsOpenPosMeasure (proxyCircleLaw (r := r) d ψ : Measure UnitAddCircle) := by
    change IsOpenPosMeasure (proxyCircleMeasure (r := r) d ψ)
    exact proxyCircleMeasure_isOpenPosMeasure d hc hr ht ψ
  exact signedCircleLawOpenPos α (proxyCircleLaw (r := r) d ψ)

/-- Paper  lem:res-full-support (Lemma 3.7) and thm:res-general
(Theorem 3.11), positive mass of every original signed-model word.
-/
theorem proxySignedWordMassPositive {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) (α : ℝ)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (((signedCircleLaw α (proxyCircleLaw (r := r) d ψ))
      (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
        (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ) := by
  letI := proxySignedCircleOpenPos d hc hr ht ψ α
  exact circleWordMassPositive _ (pow_pos (by omega : 0 < c) r) L v hv

/-- Paper  lem:res-full-support (Lemma 3.7) and thm:res-general
(Theorem 3.11), positivity of the unchanged equal average over position phases.
-/
theorem proxyMeanSignedWordMassPositive {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (α : ℝ)
    (L v : ℕ) (hv : v < (c ^ r) ^ L) :
    0 < (∑ ψ : Fin (phasePeriod r t),
      (((signedCircleLaw α (proxyCircleLaw (r := r) d ψ.val))
        (circleCylinder ((v : ℝ) / ((c ^ r : ℕ) : ℝ) ^ L)
          (((v : ℝ) + 1) / ((c ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)) /
        (phasePeriod r t : ℝ) := by
  have hq : 0 < phasePeriod r t := phasePeriod_pos (r := r) ht
  apply div_pos _ (by exact_mod_cast hq)
  apply sum_pos
  · intro ψ _hψ
    exact proxySignedWordMassPositive d hc hr ht ψ.val α L v hv
  · exact ⟨⟨0, hq⟩, mem_univ _⟩

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.signedCircleLawOpenPos
#print axioms LambertDigits.Foundations.Analytic.circleWordMassPositive
#print axioms LambertDigits.Foundations.Analytic.proxySignedCircleOpenPos
#print axioms LambertDigits.Foundations.Analytic.proxySignedWordMassPositive
#print axioms LambertDigits.Foundations.Analytic.proxyMeanSignedWordMassPositive
