import LambertDigits.Additive.Laws

/-! # Natural densities of zero, one, multiple and represented heights -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1), the three disjoint count
classes exhaust the positive prefix with its exact floor cardinality. -/
theorem prefixThreeCountClasses (a : ℕ → ℕ) (X : ℝ) :
    LambertDigits.Correlation.Natural.natFrequencyReal (fun m => a m = 0) X +
      LambertDigits.Correlation.Natural.natFrequencyReal (fun m => a m = 1) X +
      LambertDigits.Correlation.Natural.natFrequencyReal (fun m => 2 ≤ a m) X = (⌊X⌋₊ : ℝ) / X := by
  unfold LambertDigits.Correlation.Natural.natFrequencyReal LambertDigits.Arithmetic.Model.prefixCount
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  calc
    (∑ m ∈ Icc 1 ⌊X⌋₊,
      ((if a m = 0 then (1 : ℝ) else 0) + (if a m = 1 then 1 else 0) +
        (if 2 ≤ a m then 1 else 0))) = ∑ _m ∈ Icc 1 ⌊X⌋₊, (1 : ℝ) := by
      apply sum_congr rfl
      intro m _
      by_cases h0 : a m = 0
      · simp [h0]
      by_cases h1 : a m = 1
      · simp [h1]
      have h2 : 2 ≤ a m := by omega
      simp [h0, h1, h2]
    _ = (⌊X⌋₊ : ℝ) := by simp

/-- Paper: thm:additive-shift (Theorem 4.1), every positive prefix
height is either represented or has multiplicity zero. -/
theorem prefixZeroPositiveClasses (a : ℕ → ℕ) (X : ℝ) :
    LambertDigits.Correlation.Natural.natFrequencyReal (fun m => a m = 0) X +
      LambertDigits.Correlation.Natural.natFrequencyReal (fun m => 1 ≤ a m) X = (⌊X⌋₊ : ℝ) / X := by
  unfold LambertDigits.Correlation.Natural.natFrequencyReal LambertDigits.Arithmetic.Model.prefixCount
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  calc
    (∑ m ∈ Icc 1 ⌊X⌋₊,
      ((if a m = 0 then (1 : ℝ) else 0) + (if 1 ≤ a m then 1 else 0))) =
        ∑ _m ∈ Icc 1 ⌊X⌋₊, (1 : ℝ) := by
      apply sum_congr rfl
      intro m _
      by_cases h0 : a m = 0
      · simp [h0]
      have h1 : 1 ≤ a m := Nat.one_le_iff_ne_zero.mpr h0
      simp [h0, h1]
    _ = (⌊X⌋₊ : ℝ) := by simp

/-- Paper: thm:additive-shift (Theorem 4.1), all four natural densities:
zero, one, at least two, and at least one representation. -/
theorem additiveRepresentationDensities (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 0)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 1)) atTop
      (𝓝 (Real.exp (-1))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => 2 ≤ H w m)) atTop
      (𝓝 (1 - 2 * Real.exp (-1))) ∧
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => 1 ≤ H w m)) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  have h0 : Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 0)) atTop
      (𝓝 (Real.exp (-1))) := by simpa using additiveNaturalAtom hAS hw 0
  have h1 : Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => H w m = 1)) atTop
      (𝓝 (Real.exp (-1))) := by simpa using additiveNaturalAtom hAS hw 1
  have ht : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ) / X) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  refine ⟨h0, h1, ?_, ?_⟩
  · have hh := (ht.sub h0).sub h1
    have hlim : 1 - Real.exp (-1) - Real.exp (-1) = 1 - 2 * Real.exp (-1) := by ring
    rw [hlim] at hh
    apply hh.congr'
    filter_upwards [] with X
    have h := prefixThreeCountClasses (H w) X
    linarith
  · apply (ht.sub h0).congr'
    filter_upwards [] with X
    have h := prefixZeroPositiveClasses (H w) X
    linarith

/-- Paper: thm:additive-shift (Theorem 4.1), the literal image of
positive sources has natural density 1-exp(-1). -/
theorem additiveImageDensity (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal
      (fun m => m ∈ LambertDigits.Arithmetic.Model.positiveImage (shift w))) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  have heq : (fun m => m ∈ LambertDigits.Arithmetic.Model.positiveImage (shift w)) =
      (fun m => 1 ≤ H w m) := by
    funext m
    apply propext
    simpa only [LambertDigits.Arithmetic.Model.positiveImage, Set.mem_setOf_eq, Nat.one_le_iff_ne_zero]
      using (H_ne_zero_iff w m).symm
  rw [heq]
  exact (additiveRepresentationDensities hAS hw).2.2.2

end LambertDigits.Additive

#print axioms LambertDigits.Additive.prefixThreeCountClasses
#print axioms LambertDigits.Additive.prefixZeroPositiveClasses
#print axioms LambertDigits.Additive.additiveRepresentationDensities
#print axioms LambertDigits.Additive.additiveImageDensity
