import LambertDigits.Additive.Phases
import LambertDigits.Correlation.Natural.ASApplication

/-! # Uniform natural correlations for additive phases with prime value one -/
noncomputable section
open Filter LambertDigits.Collision LambertDigits.Additive.Model
open scoped Topology
namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the natural progression input.
The second multiplicative function is arbitrary, as in Theorem AS. -/
theorem additivePhaseCorrelationUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (f : ℕ → ℕ), Class f →
        ∀ (g : ℕ → ℂ), OneBoundedMultiplicative g →
        ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
        ∀ (W : ℕ) (b h₁ h₂ : ℤ), 1 ≤ W →
          (W : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) →
          h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
          |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖normalizedCorrelation (additivePhase f θ) g W b h₁ h₂ u‖ ≤
            C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hA⟩ := hAS
  obtain ⟨X₀, hX₀⟩ := hA 1 le_rfl
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [eventually_ge_atTop X₀,
    lambda_tendsto.eventually_ge_atTop 0] with X hX hlambda
  intro f hf g hg θ hθ W b h₁ h₂ hW hWr hne h₁r h₂r u hu huX
  have hprime : LambertDigits.Correlation.Interface.FullyActive 1 X (additivePhase f θ) θ := by
    intro p hp _ _
    exact additivePhase_prime hf θ hp
  have hbound := (hX₀ X hX (additivePhase f θ) g θ
    (additivePhase_oneBoundedMultiplicative hf.additive θ) hg
    hprime (LambertDigits.Correlation.Natural.distance_half_from_high hlambda hθ)
    b h₁ h₂ W hW
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using hWr) hne
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using h₁r)
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using h₂r) u hu huX).2
  rw [LambertDigits.Correlation.Natural.norm_normalized_correlation_eq_prog_sum _ _ W b h₁ h₂
    ((Real.sqrt_nonneg X).trans hu)]
  simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, neg_mul] using hbound

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the paired additive phases.
The constants and scale threshold are uniform in the additive function. -/
theorem additivePairCorrelationUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (f : ℕ → ℕ), Class f →
        ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
        ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ LambertDigits.Collision.H X →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖fCorrelation f θ b u‖ ≤ C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hc⟩ := additivePhaseCorrelationUniform hAS
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [hc, eventually_H_le_importRange ha] with X hX hH
  intro f hf θ hθ b hb hbH u hu huX
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  exact hX f hf (additivePhase f θ)
    (additivePhase_oneBoundedMultiplicative hf.additive θ)
    (-θ) hθ.neg 1 0 0 b le_rfl (by simpa using hone)
    (Ne.symm hb) hzero (hbH.trans hH) u hu huX

end LambertDigits.Additive

#print axioms LambertDigits.Additive.additivePhaseCorrelationUniform
#print axioms LambertDigits.Additive.additivePairCorrelationUniform
