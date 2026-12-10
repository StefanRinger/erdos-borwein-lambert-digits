import LambertDigits.Binary.EncodingMultiplicative
import LambertDigits.Correlation.Natural.ASApplication

/-! # Pointwise correlations for the artificial finite code

The only analytic input is the unchanged `LambertDigits.Correlation.Interface.FullyActiveCorrelationBound`.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Collision
open LambertDigits.Binary.FiniteEncoding
open scoped BigOperators Classical Topology

namespace LambertDigits.Resonance.Natural

/-- Paper: thm:res-general (Theorem 3.11), finite-code correlation
    step used in cor:res-general-natural-conditional (Corollary 3.12).
-/
theorem artificialCodeCorrelation_pointwise
    (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ sites : Finset ℕ, ∀ᶠ X : ℝ in atTop,
        ∀ (S₀ : Finset ℕ) (k c R : ℕ)
          (tags : PrimeTags (ValuationActiveTag sites S₀ k) c), 0 < c →
        ∀ (χ ψ : DirichletCharacter ℂ (c ^ R)) (t : ℕ) (θ : ℝ),
          distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) ((t : ℝ) * θ) →
        ∀ (W : ℕ) (b h₁ h₂ : ℤ), 1 ≤ W →
          (W : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) →
          h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
          |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) →
        ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
          ‖normalizedCorrelation (artificialCodeTest tags χ t (-θ))
            (artificialCodeTest tags ψ t θ) W b h₁ h₂ u‖ ≤
            C * Real.exp (-a * Real.sqrt (lambda X)) := by
  obtain ⟨a, C, ha, hC, hA⟩ := hAS
  obtain ⟨X₀, hX₀⟩ := hA 1 le_rfl
  refine ⟨a, C, ha, hC, ?_⟩
  intro sites
  filter_upwards [eventually_ge_atTop X₀,
    lambda_tendsto.eventually_ge_atTop ((sites.sup id : ℕ) : ℝ),
    lambda_tendsto.eventually_ge_atTop 0] with X hX hsites hlambda
  intro S₀ k c R tags hc χ ψ t θ hθ W b h₁ h₂ hW hWr hne h₁r h₂r u hu huX
  have hprime : LambertDigits.Correlation.Interface.FullyActive 1 X
      (artificialCodeTest tags χ t (-θ)) ((t : ℝ) * (-θ)) := by
    apply (LambertDigits.Correlation.Natural.full_active_iff 1 X _ _).mpr
    intro p hp hl _
    apply artificialCodeTest_prime_outside tags hc χ t (-θ) hp
    intro hps
    have hle : (p : ℝ) ≤ (sites.sup id : ℕ) := by
      exact_mod_cast (Finset.le_sup (f := id) hps)
    rw [Real.rpow_one] at hl
    linarith
  have hdist : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ))
      ((t : ℝ) * (-θ)) := by
    simpa only [mul_neg] using hθ.neg
  have hbound := (hX₀ X hX
    (artificialCodeTest tags χ t (-θ))
    (artificialCodeTest tags ψ t θ) ((t : ℝ) * (-θ))
    ((LambertDigits.Correlation.Natural.one_bounded_multiplicative_iff _).mpr
      (artificialCodeTest_oneBoundedMultiplicative tags hc χ t (-θ)))
    ((LambertDigits.Correlation.Natural.one_bounded_multiplicative_iff _).mpr
      (artificialCodeTest_oneBoundedMultiplicative tags hc ψ t θ))
    hprime (LambertDigits.Correlation.Natural.distance_half_from_high hlambda hdist)
    b h₁ h₂ W hW
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using hWr) hne
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using h₁r)
    (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda] using h₂r) u hu huX).2
  rw [LambertDigits.Correlation.Natural.norm_normalized_correlation_eq_prog_sum _ _ W b h₁ h₂
    ((Real.sqrt_nonneg X).trans hu)]
  simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, neg_mul] using hbound

#check @LambertDigits.Resonance.Natural.artificialCodeCorrelation_pointwise
#print axioms LambertDigits.Resonance.Natural.artificialCodeCorrelation_pointwise

end LambertDigits.Resonance.Natural
