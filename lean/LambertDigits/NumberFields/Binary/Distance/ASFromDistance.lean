import LambertDigits.NumberFields.Binary.Distance.PrimeDistance
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Main
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationExponential

/-! # The existing AS distance criterion applied to the new prime classes

the proven square-root distance is inserted
into the unchanged generic exponential-correlation theorem. Its modulus,
shift and endpoint estimates are inherited literally.
-/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.Distance
/-- The actual two-point average has a uniform exponential saving outside
the specified arcs. The second multiplicative factor is unrestricted. -/
theorem exponential_correlation_of_uniform_distance {m k : ℕ} (d : ExponentPrimeData m)
    (c : ℝ) (hc : 0 < c)
    (hdistance : ∀ A : ℝ, ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      (∀ n : ℕ, ‖g n‖ ≤ 1) → d.PrimeValues A X g θ →
      LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ((k : ℝ) * θ) →
      LambertDigits.Correlation.Interface.DistanceLowerBound g (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X)
        (c * Real.sqrt (LambertDigits.Collision.lambda X))) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ A : ℝ,
      ∀ᶠ X : ℝ in atTop, ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
        LambertDigits.Collision.OneBoundedMultiplicative g₁ →
        LambertDigits.Collision.OneBoundedMultiplicative g₂ → d.PrimeValues A X g₁ θ →
        LambertDigits.Collision.distanceOfIntegers (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ((k : ℝ) * θ) →
        ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
          (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) → h₁ ≠ h₂ →
          |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
          |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) →
          ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
            ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ ℓ r h₁ h₂ u‖ ≤
              C * Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda X))) := by
  obtain ⟨C, hC, hAS⟩ :=
    LambertDigits.Correlation.Construction.exponentialCorrelation_of_distanceCriterion LambertDigits.Correlation.Construction.distanceCriterion
  obtain ⟨a, X₀, ha, _hX₀, hbound⟩ := hAS c hc
  refine ⟨C, a, hC, ha, fun A => ?_⟩
  filter_upwards [hdistance A, eventually_ge_atTop X₀] with X hd hX
  intro g₁ g₂ θ hg₁ hg₂ hp hgap r h₁ h₂ ℓ hℓ hℓupper hneq hh₁ hh₂ u hu huX
  have hdist := hd g₁ θ hg₁.1 hp hgap
  have hdist' : LambertDigits.Correlation.Interface.DistanceLowerBound g₁ (X ^ (2 : ℕ))
      (Real.log X ^ (1 / 125 : ℝ))
      (c * Real.sqrt (LambertDigits.Correlation.Interface.lam X) - 1) :=
    LambertDigits.Correlation.Construction.distanceLowerBound_mono hdist le_rfl (by
      change c * Real.sqrt (LambertDigits.Collision.lambda X) - 1 ≤
        c * Real.sqrt (LambertDigits.Collision.lambda X)
      linarith)
  have h := hbound X hX g₁ g₂ (LambertDigits.Correlation.Construction.positiveBounded_of_normalized hg₁)
    (LambertDigits.Correlation.Construction.positiveBounded_of_normalized hg₂) hdist'
    r h₁ h₂ ℓ hℓ hℓupper hneq hh₁ hh₂ u hu huX
  rw [LambertDigits.Correlation.Natural.norm_normalized_correlation_eq_prog_sum g₁ g₂ ℓ r h₁ h₂
    ((Real.sqrt_nonneg X).trans hu)]
  exact h.2

#print axioms exponential_correlation_of_uniform_distance
end LambertDigits.NumberFields.Binary.Distance
