import LambertDigits.Applications.Classical.BinaryProduct

/-!
# A strictly positive mean circle distance

For an atomless probability measure, the circle distance between two
independent realizations is positive almost everywhere. The zeros of a
fixed distance test lie in a countable integer translate. A support
assumption on `[0,1)` is therefore unnecessary.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace LambertDigits.Applications.Classical

/-- The circle distance from a fixed point vanishes only at its
integer translates. -/
theorem circDist_eq_zero_mem_integer_translate {x y : ℝ}
    (h : LambertDigits.Averages.circDist y x = 0) :
    y ∈ Set.range (fun z : ℤ => x + (z : ℝ)) := by
  have hz : y - x - (round (y - x) : ℝ) = 0 := by
    exact abs_eq_zero.mp h
  exact ⟨round (y - x), by linarith⟩

/-- For an atomless real measure, the circle distance from every fixed
point is strictly positive almost everywhere. -/
theorem circDist_pos_ae (μ : Measure ℝ) [NullSingletonClass μ] (x : ℝ) :
    ∀ᵐ y ∂μ, 0 < LambertDigits.Averages.circDist y x := by
  filter_upwards [(Set.countable_range (fun z : ℤ => x + (z : ℝ))).ae_notMem μ]
    with y hy
  exact lt_of_le_of_ne (LambertDigits.Averages.circDist_nonneg y x)
    (fun h => hy (circDist_eq_zero_mem_integer_translate h.symm))

/-- Two independent realizations of an atomless probability measure
have strictly positive circle distance almost everywhere. -/
theorem circDist_product_pos_ae (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, 0 < LambertDigits.Averages.circDist p.2 p.1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const
    (measurable_circDist_pair.comp (measurable_snd.prodMk measurable_fst)))).mpr
  exact Eventually.of_forall (circDist_pos_ae μ)

/-- The product form of the strictly positive mean distance. -/
theorem integral_circDist_product_pos (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    0 < ∫ p : ℝ × ℝ, LambertDigits.Averages.circDist p.2 p.1 ∂μ.prod μ := by
  have hi := integrable_circDist (μ.prod μ) measurable_snd measurable_fst
  have hn : 0 ≤ (fun p : ℝ × ℝ => LambertDigits.Averages.circDist p.2 p.1) :=
    fun _ => LambertDigits.Averages.circDist_nonneg _ _
  by_contra h
  have hz : (∫ p : ℝ × ℝ, LambertDigits.Averages.circDist p.2 p.1 ∂μ.prod μ) = 0 :=
    le_antisymm (le_of_not_gt h) (integral_nonneg hn)
  have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  obtain ⟨p, hp, hp0⟩ := ((circDist_product_pos_ae μ).and hae).exists
  exact (ne_of_gt hp) hp0

/-- Atomlessness gives the strictly positive product mean distance
needed in the proof of Corollary.
-/
theorem integral_integral_circDist_pos (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    0 < ∫ x, ∫ y, LambertDigits.Averages.circDist y x ∂μ ∂μ := by
  have hi := integrable_circDist (μ.prod μ) measurable_snd measurable_fst
  simpa only [MeasureTheory.integral_prod _ hi] using integral_circDist_product_pos μ

theorem realPairIntegral_pos (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    0 < realPairIntegral μ :=
  integral_integral_circDist_pos μ

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.circDist_pos_ae
#print axioms LambertDigits.Applications.Classical.integral_integral_circDist_pos
#print axioms LambertDigits.Applications.Classical.realPairIntegral_pos
