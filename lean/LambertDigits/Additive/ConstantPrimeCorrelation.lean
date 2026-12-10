import LambertDigits.Additive.NaturalCorrelation

/-! # The fully active AS input on the c frequency arcs

For prime value c, separation is measured at c times the frequency.
The arbitrary second multiplicative function is retained explicitly.
-/

noncomputable section
open Filter LambertDigits.Collision LambertDigits.Additive.Model
open scoped Topology

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the natural progression input for prime value c. The exceptional
frequencies are precisely the c rational arcs, not only the integer arc. -/
theorem constantPrimePhaseCorrelationUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (c : ℕ) (f : ℕ → ℕ), additive f →
        (∀ p : ℕ, p.Prime → f p = c) →
        ∀ (g : ℕ → ℂ), OneBoundedMultiplicative g →
        ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) ((c : ℝ) * θ) →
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
  intro c f hf hfp g hg θ hθ W b h₁ h₂ hW hWr hne h₁r h₂r u hu huX
  have hprime : LambertDigits.Correlation.Interface.FullyActive 1 X (additivePhase f θ) ((c : ℝ) * θ) := by
    intro p hp _ _
    simp only [additivePhase, hfp p hp, mul_comm θ]
    rfl
  have hbound := (hX₀ X hX (additivePhase f θ) g ((c : ℝ) * θ)
    (additivePhase_oneBoundedMultiplicative hf θ) hg
    hprime (LambertDigits.Correlation.Natural.distance_half_from_high hlambda hθ)
    b h₁ h₂ W hW
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using hWr) hne
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using h₁r)
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using h₂r) u hu huX).2
  rw [LambertDigits.Correlation.Natural.norm_normalized_correlation_eq_prog_sum _ _ W b h₁ h₂
    ((Real.sqrt_nonneg X).trans hu)]
  simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, neg_mul] using hbound

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
paired additive phases are uniformly small off the c frequency arcs. -/
theorem constantPrimePairCorrelationUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (c : ℕ) (f : ℕ → ℕ), additive f →
        (∀ p : ℕ, p.Prime → f p = c) →
        ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) ((c : ℝ) * θ) →
        ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| ≤ LambertDigits.Collision.H X →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖fCorrelation f θ b u‖ ≤ C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hc⟩ := constantPrimePhaseCorrelationUniform hAS
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [hc, eventually_H_le_importRange ha] with X hX hH
  intro c f hf hfp θ hθ b hb hbH u hu huX
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  exact hX c f hf hfp (additivePhase f θ)
    (additivePhase_oneBoundedMultiplicative hf θ)
    (-θ) (by simpa only [mul_neg] using hθ.neg) 1 0 0 b le_rfl
    (by simpa using hone) (Ne.symm hb) hzero (hbH.trans hH) u hu huX

end LambertDigits.Additive

#print axioms LambertDigits.Additive.constantPrimePhaseCorrelationUniform
#print axioms LambertDigits.Additive.constantPrimePairCorrelationUniform
