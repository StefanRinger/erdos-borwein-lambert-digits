import LambertDigits.Correlation.Natural.NatCorrelation

/-! # From every scale to the existing logarithmic integral -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Correlation.Natural

/-- On the root-scale window, the existing logarithmic integral contract
follows from a bound at each individual scale, with functions fixed. -/
theorem logarithmic_mean_le_of_pointwise
    (g₁ g₂ : ℕ → ℂ) (hg₁ : ∀ n, ‖g₁ n‖ ≤ 1) (hg₂ : ∀ n, ‖g₂ n‖ ≤ 1)
    (h : ℕ) {X B : ℝ} (hX : 1 < X) (hB : 0 ≤ B)
    (hb : ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ ≤ B) :
    LambertDigits.Collision.logarithmicMean
      (fun u => ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖) X ≤ B := by
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX.le
  have hi := LambertDigits.PrimeInputs.integrable_on_norm_correlation_div g₁ g₂ hg₁ hg₂
    (show 1 ≤ (1 : ℕ) from le_rfl) 0 (h : ℤ) 0 hX.le
  have hiB : MeasureTheory.IntegrableOn (fun u : ℝ => B / u)
      (Set.Icc (Real.sqrt X) X) :=
    LambertDigits.PrimeInputs.weighted_integrableOn measurable_const hs (abs_nonneg B)
      (fun _ _ => le_rfl)
  have hm : (∫ u in Set.Icc (Real.sqrt X) X,
      ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u) ≤
        ∫ u in Set.Icc (Real.sqrt X) X, B / u := by
    apply MeasureTheory.setIntegral_mono_on hi hiB measurableSet_Icc
    intro u hu
    exact div_le_div_of_nonneg_right (hb u hu) ((Real.sqrt_nonneg X).trans hu.1)
  have hm' := div_le_div_of_nonneg_right hm (Real.log_pos hX).le
  change LambertDigits.Collision.logarithmicMean _ X ≤
    LambertDigits.Collision.logarithmicMean (fun _ => B) X at hm'
  rw [LambertDigits.PrimeInputs.logarithmic_mean_const B hX] at hm'
  exact hm'.trans (by linarith)

#print axioms logarithmic_mean_le_of_pointwise

end LambertDigits.Correlation.Natural
