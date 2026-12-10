import LambertDigits.Pisot.Geometry.Definitions

/-! # Finiteness and normalization of the Parry measure

The formula from Appendix is unchanged. Its index-zero summand has mass one,
and every summand has total mass bounded by its geometric weight. Thus the raw
measure is nonzero and finite whenever `1 < beta`, and the stated normalization
is a probability measure.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LambertDigits.Pisot.Geometry

/-- The endpoint orbit used in Parry's formula stays in the closed unit interval.
At positive times it lies in the half-open unit interval. -/
theorem betaMap_iterate_one_mem_Icc (β : ℝ) (n : ℕ) :
    (betaMap β)^[n] 1 ∈ Set.Icc (0 : ℝ) 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The first summand alone contributes mass one, for every real parameter. -/
theorem one_le_parryRawMeasure_univ (β : ℝ) :
    (1 : ℝ≥0∞) ≤ parryRawMeasure β Set.univ := by
  rw [parryRawMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simpa using (ENNReal.le_tsum (f := fun n : ℕ =>
    (ENNReal.ofReal ((β ^ n)⁻¹) •
      volume.restrict (Set.Ico (0 : ℝ) ((betaMap β)^[n] 1))) Set.univ) 0)

/-- Geometric domination makes the total raw Parry mass finite. -/
theorem parryRawMeasure_univ_lt_top {β : ℝ} (hβ : 1 < β) :
    parryRawMeasure β Set.univ < ⊤ := by
  have hw : Summable (fun n : ℕ => (β ^ n)⁻¹) := by
    simpa only [one_div] using
      (summable_one_div_pow_of_le (m := β) (f := fun n => n) hβ (fun _ => le_rfl))
  rw [parryRawMeasure, Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hw.tsum_ofReal_lt_top
  intro n
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico]
  simp only [sub_zero, smul_eq_mul]
  exact mul_le_of_le_one_right'
    (ENNReal.ofReal_le_one.mpr (betaMap_iterate_one_mem_Icc β n).2)

/-- The raw measure is nonzero because its total mass is at least one. -/
theorem parryRawMeasure_ne_zero (β : ℝ) : parryRawMeasure β ≠ 0 := by
  intro hzero
  have hmass := one_le_parryRawMeasure_univ β
  simpa [hzero] using hmass

/-- The unchanged Parry formula defines a probability measure for every base
greater than one, without any algebraicity assumption. -/
theorem parryMeasure_isProbabilityMeasure {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (parryMeasure β) := by
  letI : IsFiniteMeasure (parryRawMeasure β) :=
    ⟨parryRawMeasure_univ_lt_top hβ⟩
  letI : NeZero (parryRawMeasure β) := ⟨parryRawMeasure_ne_zero β⟩
  change IsProbabilityMeasure ((parryRawMeasure β Set.univ)⁻¹ • parryRawMeasure β)
  infer_instance

/-- The normalization denominator is the actual total raw mass. -/
theorem parryMeasure_univ {β : ℝ} (hβ : 1 < β) :
    parryMeasure β Set.univ = 1 := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ
  exact measure_univ

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.parryRawMeasure_univ_lt_top
#print axioms LambertDigits.Pisot.Geometry.parryMeasure_isProbabilityMeasure
#print axioms LambertDigits.Pisot.Geometry.parryMeasure_univ
