import LambertDigits.Resonance.Geometry.Converse.CoverageLocal

/-!
# Quantitative coverage with the same arbitrarily coupled full Poisson sample
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false

/-- The full finite loss formula. Every count and event is the actual one
from the printed bottom/reserve construction; the mask is left under the
original coupled law. -/
theorem paper_cell_coverage_coupled_eventually :
    ∀ᶠ μ : ℝ in atTop,
      ∀ p : Ω → ℝ, (∀ ω, 0 ≤ p ω) → HasSum p 1 →
      ∀ Z : Ω → (ι → ℕ),
      (∀ x, weightedPushforward p Z x = poissonProductWeight (fun _ : ι => μ) x) →
      ∀ α : ℝ, ∀ b vbar : ℤ, ∀ j : ι → ℤ, ∀ S : Finset ι,
      (∀ u ∈ S, InPaperCell α μ b (poissonCellHeight μ) vbar (j u)) →
      ∀ M : Ω → Finset ι, ∀ k L₀ : ℕ, ∀ τ : ℝ,
      0 < τ → 4 * τ ≤ (S.card : ℝ) * centralPoissonConstant →
      ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) ≤
        (∑' ω, p ω *
          (paperCellPivotCount (M ω) (modelHeights α vbar j (Z ω)) b
            (poissonCellHeight μ) k L₀ τ : ℝ)) +
        ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) *
          (Real.exp (-((S.card : ℝ) * L₀ * centralPoissonConstant / (poissonCellHeight μ : ℝ))) +
            4 / ((S.card : ℝ) * centralPoissonConstant)) +
        (1 + ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) / τ) *
          (∑ u ∈ S, weightedEventMass p {ω | u ∉ M ω}) := by
  filter_upwards [paper_cell_model_losses_eventually (ι := ι)] with μ hloss
  intro p hp hs Z hmarginal α b vbar j S hS M k L₀ τ hτ hτmean
  have h := bottom_reserve_coverage_coupled hp hs
    (poissonProductWeight (fun _ : ι => μ)) Z hmarginal S M (modelHeights α vbar j)
    (range (poissonCellHeight μ / (k + L₀))) (paperBottom b k L₀)
    (paperReserve b (poissonCellHeight μ)) hτ
    (fun i _ r _ hir => paperBottom_disjoint b k L₀ i r hir)
  obtain ⟨hbottom, hreserve⟩ := hloss α b vbar j S hS k L₀ τ hτ hτmean
  have hb := sum_le_sum hbottom
  simp only [sum_const, nsmul_eq_mul, card_range] at hb
  have hr := mul_le_mul_of_nonneg_left hreserve
    (Nat.cast_nonneg (poissonCellHeight μ / (k + L₀)) :
      (0 : ℝ) ≤ (poissonCellHeight μ / (k + L₀) : ℕ))
  simp only [card_range] at h
  change ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) ≤
    (∑' ω, p ω * (activePivotCount (M ω) (modelHeights α vbar j (Z ω))
      (range (poissonCellHeight μ / (k + L₀))) (paperBottom b k L₀)
      (paperReserve b (poissonCellHeight μ)) τ : ℝ)) + _ + _
  linarith

/-- The actual mask loss is controlled solely by its original marginal
failure probabilities. There is no assumption about conditioning on Z. -/
theorem paper_cell_coverage_of_mask_budget_eventually :
    ∀ᶠ μ : ℝ in atTop,
      ∀ p : Ω → ℝ, (∀ ω, 0 ≤ p ω) → HasSum p 1 →
      ∀ Z : Ω → (ι → ℕ),
      (∀ x, weightedPushforward p Z x = poissonProductWeight (fun _ : ι => μ) x) →
      ∀ α : ℝ, ∀ b vbar : ℤ, ∀ j : ι → ℤ, ∀ S : Finset ι,
      (∀ u ∈ S, InPaperCell α μ b (poissonCellHeight μ) vbar (j u)) →
      ∀ M : Ω → Finset ι, ∀ k L₀ : ℕ, ∀ τ pout : ℝ,
      0 < τ → 4 * τ ≤ (S.card : ℝ) * centralPoissonConstant →
      (∀ u ∈ S, weightedEventMass p {ω | u ∉ M ω} ≤ pout) →
      ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) *
          (1 - Real.exp (-((S.card : ℝ) * L₀ * centralPoissonConstant / (poissonCellHeight μ : ℝ))) -
            4 / ((S.card : ℝ) * centralPoissonConstant)) -
        (1 + ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) / τ) *
          (S.card : ℝ) * pout ≤
        ∑' ω, p ω *
          (paperCellPivotCount (M ω) (modelHeights α vbar j (Z ω)) b
            (poissonCellHeight μ) k L₀ τ : ℝ) := by
  filter_upwards [paper_cell_coverage_coupled_eventually (Ω := Ω) (ι := ι)] with μ hcoverage
  intro p hp hs Z hmarginal α b vbar j S hS M k L₀ τ pout hτ hτmean hmask
  have h := hcoverage p hp hs Z hmarginal α b vbar j S hS M k L₀ τ hτ hτmean
  have hsum := sum_le_sum hmask
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hcoef : 0 ≤ 1 + ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) / τ := by positivity
  have hmaskloss := mul_le_mul_of_nonneg_left hsum hcoef
  nlinarith

#print axioms paper_cell_coverage_coupled_eventually
#print axioms paper_cell_coverage_of_mask_budget_eventually

end LambertDigits.Resonance.Geometry.Converse
