import LambertDigits.NumberFields.Binary.Law.CaseIIArcs
import LambertDigits.Collision.Truncation

/-! # Exact high-arc integration bounds for original marked pairs -/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision
open scoped Classical BigOperators Topology

namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the actual two-arc source average retains a uniform norm bound.
-/
theorem caseIIArcSourceMeanNormLe (R γ b : ℕ) (u v B : ℝ)
    (h : ∀ j : Fin 2,
      ‖originalPairPhaseMean d 1 R γ b u (((j.val : ℝ) + v) / (2 : ℝ))‖ ≤ B) :
    ‖caseIIArcSourceMean d R γ b u v‖ ≤ B := by
  rw [caseIIArcSourceMeanEq, norm_mul]
  have hn : ‖(1 / (2 : ℂ))‖ = 1 / (2 : ℝ) := by simp
  rw [hn]
  calc
    _ ≤ (1 / (2 : ℝ)) * ∑ j : Fin 2,
        ‖originalPairPhaseMean d 1 R γ b u (((j.val : ℝ) + v) / (2 : ℝ))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (2 : ℝ)) * ∑ _j : Fin 2, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj => h j)) (by positivity)
    _ = B := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

/-- the true high two-arc contribution costs exactly H times the correlation error.
-/
theorem caseIIArcHighContributionBound (R γ : ℕ)
    {X u B : ℝ} (hlambda : 0 < lambda X) (hB : 0 ≤ B)
    (hCorr : ∀ θ : ℝ,
      distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) (θ * 2) →
        ∀ b ∈ Icc 1 (H X), ‖originalPairPhaseMean d 1 R γ b u θ‖ ≤ B) :
    ‖caseIIArcHighContribution d R γ X u‖ ≤ (H X : ℝ) * B := by
  have htR : (2 : ℝ) ≠ 0 := by norm_num
  have hb (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      ‖∫ v, (highWeight X v : ℂ) * caseIIArcSourceMean d R γ b u v ∂frequencyMass‖ ≤ B := by
    have he := norm_integral_le_of_norm_le_const (μ := frequencyMass)
      (f := fun v => (highWeight X v : ℂ) * caseIIArcSourceMean d R γ b u v) (C := B)
    rw [frequency_mass_real_univ, mul_one] at he
    apply he
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
      (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))] with v hv
    by_cases hz : highWeight X v = 0
    · simpa only [hz, Complex.ofReal_zero, zero_mul, norm_zero] using hB
    · have hd := high_weight_support hlambda
        (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩) hz
      have hmean : ‖caseIIArcSourceMean d R γ b u v‖ ≤ B := by
        apply caseIIArcSourceMeanNormLe d R γ b u v B
        intro j
        apply hCorr _ _ b hb
        have heq : (((j.val : ℝ) + v) / (2 : ℝ)) * (2 : ℝ) =
            (j.val : ℝ) + v := by field_simp [htR]
        rw [heq]
        intro k
        have hh := hd (k - (j.val : ℤ))
        simp only [Int.cast_sub, Int.cast_natCast] at hh
        convert hh using 1 <;> congr 1 <;> ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (high_weight_nonneg X v)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (high_weight_le_one X v)).trans hmean
  unfold caseIIArcHighContribution
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hb)

#print axioms caseIIArcHighContributionBound
end LambertDigits.NumberFields.Binary.Law
