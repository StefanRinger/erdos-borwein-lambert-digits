import LambertDigits.Pairs.FixedGap.HighFrequencyBounds
import LambertDigits.Pairs.FixedGap.FourierProgressions

/-! # The uniform high-frequency remainder for the genuine progression count -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical BigOperators Topology
namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: lem:sg-progressions (Lemma C.2), the high-frequency error has absolute constants before all local data. -/
theorem highFrequencyProgressionEstimate (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ {c t : ℕ} (d : LambertDigits.Resonance.Natural.PureLocalFactors c t)
        (b : ℕ), 1 ≤ b → ∀ m : ℤ, ∀ᶠ u : ℝ in atTop,
          ∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ (25 : ℕ) →
            ∀ s : ℤ, (W : ℝ) / u *
              ‖(progressionCount d b m s W u : ℂ) -
                ∑ n ∈ initialClass u W (naturalResidue W s),
                  trueLowPart d b m (LambertDigits.Collision.L₀ u) n‖ ≤
                C * Real.exp (-(a * Real.sqrt (LambertDigits.Correlation.Interface.lam u))) := by
  obtain ⟨a, C, ha, hC, hbound⟩ := phaseProgressionEstimate hAS
  refine ⟨a, C, ha, hC, ?_⟩
  intro c t d b hb m
  filter_upwards [hbound d b hb m, eventually_ge_atTop (1 : ℝ),
    lambdaTendstoAtTop.eventually_gt_atTop 0,
    LambertDigits.Collision.L₀_tendsto.eventually_ge_atTop 4] with u hu hu1 hlam hL
  intro W hW hWbound s
  rw [progressionFourierSplit d b m s u (by omega) hL]
  apply normalizedResonanceIntegralBound (show 0 < t by have := d.one_le_t; omega)
    _ (div_nonneg (Nat.cast_nonneg _) (by linarith))
  intro j hj x hx
  exact weightedPhaseProgressionBound d b m s u (by positivity) hlam
    (fun θ haway => hu θ haway W hW hWbound s) j
    (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.highFrequencyProgressionEstimate
