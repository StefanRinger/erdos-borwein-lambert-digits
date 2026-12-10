import LambertDigits.Partial.OriginalArcPairs
import LambertDigits.Collision.Truncation

/-! # Exact high-arc integration bounds for original marked pairs -/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision
open scoped Classical BigOperators Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-high-bound (Equation C.6; Theorem),
the actual t-arc source average retains a uniform norm bound.
-/
theorem originalArcSourceMeanNormLe (r R γ b : ℕ) (u v B : ℝ)
    (h : ∀ j : Fin t,
      ‖originalPairPhaseMean d r R γ b u (((j.val : ℝ) + v) / (t : ℝ))‖ ≤ B) :
    ‖originalArcSourceMean d r R γ b u v‖ ≤ B := by
  have htR : (0 : ℝ) < t := by exact_mod_cast d.one_le_t
  rw [originalArcSourceMeanEq, norm_mul]
  have hn : ‖(1 / (t : ℂ))‖ = 1 / (t : ℝ) := by simp
  rw [hn]
  calc
    _ ≤ (1 / (t : ℝ)) * ∑ j : Fin t,
        ‖originalPairPhaseMean d r R γ b u (((j.val : ℝ) + v) / (t : ℝ))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (t : ℝ)) * ∑ _j : Fin t, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj => h j)) (by positivity)
    _ = B := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [htR.ne']

/-- Paper: eq:res-high-bound (Equation C.6; Theorem),
the true high t-arc contribution costs exactly H times the correlation error.
-/
theorem originalArcHighContributionBound (r R γ : ℕ)
    {X u B : ℝ} (hlambda : 0 < lambda X) (hB : 0 ≤ B)
    (hCorr : ∀ θ : ℝ,
      distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) (θ * t) →
        ∀ b ∈ Icc 1 (H X), ‖originalPairPhaseMean d r R γ b u θ‖ ≤ B) :
    ‖originalArcHighContribution d r R γ X u‖ ≤ (H X : ℝ) * B := by
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt d.one_le_t)
  have hb (b : ℕ) (hb : b ∈ Icc 1 (H X)) :
      ‖∫ v, (highWeight X v : ℂ) * originalArcSourceMean d r R γ b u v ∂frequencyMass‖ ≤ B := by
    have he := norm_integral_le_of_norm_le_const (μ := frequencyMass)
      (f := fun v => (highWeight X v : ℂ) * originalArcSourceMean d r R γ b u v) (C := B)
    rw [frequency_mass_real_univ, mul_one] at he
    apply he
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
      (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))] with v hv
    by_cases hz : highWeight X v = 0
    · simpa only [hz, Complex.ofReal_zero, zero_mul, norm_zero] using hB
    · have hd := high_weight_support hlambda
        (abs_le.mpr ⟨by linarith [hv.1], hv.2⟩) hz
      have hmean : ‖originalArcSourceMean d r R γ b u v‖ ≤ B := by
        apply originalArcSourceMeanNormLe d r R γ b u v B
        intro j
        apply hCorr _ _ b hb
        have heq : (((j.val : ℝ) + v) / (t : ℝ)) * (t : ℝ) =
            (j.val : ℝ) + v := by field_simp [htR]
        rw [heq]
        intro k
        have hh := hd (k - (j.val : ℤ))
        simp only [Int.cast_sub, Int.cast_natCast] at hh
        convert hh using 1 <;> congr 1 <;> ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (high_weight_nonneg X v)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (high_weight_le_one X v)).trans hmean
  unfold originalArcHighContribution
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hb)

end LambertDigits.Partial
