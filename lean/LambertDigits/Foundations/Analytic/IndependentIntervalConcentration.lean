import LambertDigits.Foundations.Analytic.IndependentRandomIntervals

/-! The printed supremum of fixed interval probabilities. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical
namespace LambertDigits.Foundations.Analytic
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Paper: rem:instances (Remark F.14), the supremum over all fixed
closed intervals of length at most delta, without any lattice restriction. -/
def intervalConcentration (μ : Measure Ω) (Y : Ω → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ l : ℝ, ⨆ r : ℝ, ⨆ (_ : l ≤ r), ⨆ (_ : r-l ≤ δ), μ (Y ⁻¹' Set.Icc l r)

/-- Paper: rem:instances (Remark F.14), the same concentration as a real probability. -/
def realIntervalConcentration (μ : Measure Ω) (Y : Ω → ℝ) (δ : ℝ) : ℝ :=
  (intervalConcentration μ Y δ).toReal

/-- Paper: rem:instances (Remark F.14), every fixed allowed interval is
majorized by the printed supremum. -/
theorem intervalMassLeConcentration (μ : Measure Ω) (Y : Ω → ℝ) (δ l r : ℝ)
    (hlr : l ≤ r) (hwidth : r-l ≤ δ) :
    μ (Y ⁻¹' Set.Icc l r) ≤ intervalConcentration μ Y δ :=
  le_iSup_of_le l (le_iSup_of_le r (le_iSup_of_le hlr (le_iSup_of_le hwidth le_rfl)))

/-- Paper: rem:instances (Remark F.14), concentration is a probability. -/
theorem intervalConcentrationLeOne (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (δ : ℝ) : intervalConcentration μ Y δ ≤ 1 := by
  refine iSup_le fun l => iSup_le fun r => iSup_le fun hlr => iSup_le fun hw => ?_
  exact prob_le_one

/-- Paper: rem:instances (Remark F.14), passage to real probabilities
loses no mass in the supremum. -/
theorem ofRealRealIntervalConcentration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (δ : ℝ) :
    ENNReal.ofReal (realIntervalConcentration μ Y δ) = intervalConcentration μ Y δ := by
  exact ENNReal.ofReal_toReal (ne_of_lt ((intervalConcentrationLeOne μ Y δ).trans_lt (by simp)))

/-- Paper: rem:instances (Remark F.14), automatic T2 for arbitrary
independent measurable pivots on the existing tower geometry. -/
def independentConcentrationTower {ι : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : LambertDigits.Foundations.Entropy.TowerGeometry μ ι)
    (hY : ∀ m < D.P, Measurable (D.Y m))
    (hindep : ∀ m < D.P,
      Indep (D.G m) (MeasurableSpace.comap (D.Y m) (inferInstance : MeasurableSpace ℝ)) μ) :
    LambertDigits.Foundations.Entropy.TowerData μ ι where
  toTowerGeometry := {
    D with
    theta := fun m => realIntervalConcentration μ (D.Y m) (D.width+D.tau m)
    theta_nonneg := fun m hm => ENNReal.toReal_nonneg }
  interval_bound := by
    intro m hm L R hL hR hwidth
    try dsimp only
    rw [ofRealRealIntervalConcentration]
    apply independentRandomIntervalBound (D.sigma_le m hm) (D.Y m) (hY m hm)
      (hindep m hm) (D.width+D.tau m) (intervalConcentration μ (D.Y m) (D.width+D.tau m))
      (fun l r hlr hw => intervalMassLeConcentration μ (D.Y m) _ l r hlr hw)
      L R hL hR
    intro ω
    exact ⟨(hwidth ω).1, by linarith [(hwidth ω).2]⟩

/-- Paper: rem:instances (Remark F.14), the full tower product with the
literal interval suprema for arbitrary independent real pivots. -/
theorem independentConcentrationTowerBound {ι : Type*} [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : LambertDigits.Foundations.Entropy.TowerGeometry μ ι)
    (hY : ∀ m < D.P, Measurable (D.Y m))
    (hindep : ∀ m < D.P,
      Indep (D.G m) (MeasurableSpace.comap (D.Y m) (inferInstance : MeasurableSpace ℝ)) μ) :
    μ.real (D.U ⁻¹' ⋃ i, Set.Icc (D.a i) (D.b i)) ≤
      ∏ m ∈ Finset.range D.P, realIntervalConcentration μ (D.Y m) (D.width+D.tau m) :=
  LambertDigits.Foundations.Entropy.lem_tower_real (independentConcentrationTower μ D hY hindep)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.intervalMassLeConcentration
#print axioms LambertDigits.Foundations.Analytic.intervalConcentrationLeOne
#print axioms LambertDigits.Foundations.Analytic.ofRealRealIntervalConcentration
#print axioms LambertDigits.Foundations.Analytic.independentConcentrationTowerBound
