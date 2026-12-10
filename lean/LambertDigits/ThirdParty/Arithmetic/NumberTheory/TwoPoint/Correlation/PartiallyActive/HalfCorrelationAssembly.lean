/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDefinitions
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfCorrelationExponential

/-! The exact half-density distance minimum and exponential correlation assembly. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter
open scoped Topology
noncomputable section

/-- Paper: prop:half-import (Proposition E.16), the common distance
    minimum supplied by both cases of Lemma E.15. -/
theorem halfDistance_unified (hHalf : HalfPrimeDistance (1 / 2)) :
    ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1 / 2) B →
        ∀ (g : ℕ → ℂ) (θ : ℝ), PositiveBoundedMultiplicative g →
          PartialPrimeValues P₀ A X g θ →
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) θ →
          DistanceLowerBound g (X ^ (2 : ℕ)) (Real.log X ^ (1 / 125 : ℝ))
            (min (Real.sqrt (lam X) / 20) (halfMismatch P₀ A X) - 1) := by
  intro A hA B hB
  obtain ⟨Xp,hXp,hp⟩ := hHalf A hA B hB
  obtain ⟨Xl,hl⟩ := eventually_atTop.mp (tendsto_lam.eventually_ge_atTop 4)
  refine ⟨max Xp Xl, hXp.trans (le_max_left _ _), ?_⟩
  intro X hXX P₀ hP₀ g θ hg hactive haway
  have hXpX := (le_max_left _ _).trans hXX
  have hlam := hl X ((le_max_right _ _).trans hXX)
  have hh := hp X hXpX P₀ hP₀ g θ hg hactive
  by_cases hn : PhaseDistanceAtMost (lam X ^ (-(1 / 4 : ℝ))) (θ - 1 / 2)
  · apply distanceLowerBound_mono (hh.1 hn) le_rfl
    apply sub_le_sub_right
    apply min_le_min _ le_rfl
    have hs : 2 ≤ Real.sqrt (lam X) := Real.le_sqrt_of_sq_le (by norm_num; exact hlam)
    have he := Real.sq_sqrt (show 0 ≤ lam X by linarith)
    nlinarith
  · have hawayHalf : DistanceAtLeast (lam X ^ (-(1 / 4 : ℝ))) (θ - 1 / 2) := by
      intro k
      exact le_of_lt (lt_of_not_ge (fun h => hn ⟨k,h⟩))
    apply distanceLowerBound_mono (hh.2 haway hawayHalf) le_rfl
    have hmin := min_le_left (Real.sqrt (lam X) / 20) (halfMismatch P₀ A X)
    nlinarith [Real.sqrt_nonneg (lam X)]

/-- Paper: prop:half-import (Proposition E.16(ii)), absolute C before
    c₁, all local values and frequencies uniform, and the complete AS
    progression conclusion from the literal mismatch hypothesis. -/
theorem halfExponentialCorrelation_of_halfDistance
    (hD : DistanceCriterion) (hHalf : HalfPrimeDistance (1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ c₁ : ℝ, 0 < c₁ →
      ∃ a : ℝ, 0 < a ∧ ∀ A : ℝ, 1 ≤ A → ∀ B : ℝ, 1 ≤ B →
      ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ P₀ : Set ℕ, MertensDensity P₀ (1 / 2) B →
        c₁ * Real.sqrt (lam X) ≤ halfMismatch P₀ A X →
        ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
          PositiveBoundedMultiplicative g₁ → PositiveBoundedMultiplicative g₂ →
          PartialPrimeValues P₀ A X g₁ θ →
          DistanceAtLeast ((1 / 2 : ℝ) * lam X ^ (-(1 / 4 : ℝ))) θ →
          ∀ (r h₁ h₂ : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
            (ℓ : ℝ) ≤ Real.exp (a * Real.sqrt (lam X)) → h₁ ≠ h₂ →
            |(h₁ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            |(h₂ : ℝ)| ≤ Real.exp (a * Real.sqrt (lam X)) →
            ∀ u : ℝ, Real.sqrt X ≤ u → u ≤ X →
              (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ 0 ⌊u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) ∧
              (ℓ : ℝ) / u * ‖progressionCorrelationSum g₁ g₂ h₁ h₂ r ℓ ⌊u⌋₊ ⌊2 * u⌋₊‖ ≤
                C * Real.exp (-(a * Real.sqrt (lam X))) := by
  obtain ⟨C,hC,hcorr⟩ := exponentialCorrelation_of_distanceCriterion hD
  refine ⟨C,hC,?_⟩
  intro c₁ hc₁
  let δ := min c₁ (1 / 20)
  have hδ : 0 < δ := lt_min hc₁ (by norm_num)
  obtain ⟨a,Xc,ha,hXc,hc⟩ := hcorr δ hδ
  refine ⟨a,ha,?_⟩
  intro A hA B hB
  obtain ⟨Xp,hXp,hp⟩ := halfDistance_unified hHalf A hA B hB
  refine ⟨max Xp Xc,hXp.trans (le_max_left _ _),?_⟩
  intro X hXX P₀ hP₀ hDelta g₁ g₂ θ hg₁ hg₂ hactive haway
  have hdist := hp X ((le_max_left _ _).trans hXX) P₀ hP₀ g₁ θ hg₁ hactive haway
  have hmin : δ * Real.sqrt (lam X) ≤
      min (Real.sqrt (lam X) / 20) (halfMismatch P₀ A X) := by
    apply le_min
    · have hδhi : δ ≤ 1 / 20 := min_le_right _ _
      have hh := mul_le_mul_of_nonneg_right hδhi (Real.sqrt_nonneg (lam X))
      linarith
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg (lam X))).trans hDelta
  exact hc X ((le_max_right _ _).trans hXX) g₁ g₂ hg₁ hg₂
    (distanceLowerBound_mono hdist le_rfl (sub_le_sub_right hmin 1))

#print axioms halfDistance_unified
#print axioms halfExponentialCorrelation_of_halfDistance
end
end LambertDigits.Correlation.Construction
