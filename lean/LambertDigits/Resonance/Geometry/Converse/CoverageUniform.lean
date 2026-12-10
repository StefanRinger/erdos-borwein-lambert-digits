import LambertDigits.Resonance.Geometry.Converse.CoverageCoupling

/-!
# A threshold uniform in the growing source alphabet

The finite coverage lemmas quantify their alphabet before the
limit. This module reuses their elementary proofs with the alphabet
inside the eventual quantifier. The sole common threshold is the scalar
bottom/reserve mass estimate. Hence the actual read dimension may grow
with Y; no interchange of eventually and forall is assumed.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse
set_option backward.isDefEq.respectTransparency false

theorem paper_cell_model_losses_uniform_eventually :
    ∀ᶠ μ : ℝ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ α : ℝ, ∀ b vbar : ℤ, ∀ j : ι → ℤ, ∀ S : Finset ι,
      (∀ u ∈ S, InPaperCell α μ b (poissonCellHeight μ) vbar (j u)) →
      ∀ k L₀ : ℕ, ∀ τ : ℝ, 0 < τ → 4 * τ ≤ (S.card : ℝ) * centralPoissonConstant →
      (∀ i ∈ range (poissonCellHeight μ / (k + L₀)),
        weightedEventMass (poissonProductWeight (fun _ : ι => μ))
            {x | ¬∃ u ∈ S, modelHeights α vbar j x u ∈ paperBottom b k L₀ i} ≤
          Real.exp (-((S.card : ℝ) * L₀ * centralPoissonConstant / (poissonCellHeight μ : ℝ)))) ∧
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
          {x | ((reserveSites S (modelHeights α vbar j x) (paperReserve b (poissonCellHeight μ))).card : ℝ) < 2 * τ} ≤
        4 / ((S.card : ℝ) * centralPoissonConstant) := by
  filter_upwards [paper_bottom_reserve_masses_eventually, eventually_ge_atTop (36 : ℝ)] with μ hmass hμ
  intro ι _ _ α b vbar j S hS k L₀ τ hτ hτmean
  have hμ₀ : 0 ≤ μ := by linarith
  constructor
  · intro i hi
    let E : ι → Set ℕ := fun u =>
      {n | (n : ℤ) - siteOffset α vbar (j u) ∈ paperBottom b k L₀ i}
    have hmean : (S.card : ℝ) * L₀ * centralPoissonConstant / (poissonCellHeight μ : ℝ) ≤
        ∑ u ∈ S, poissonEventMass μ (E u) := by
      have hsum := sum_le_sum (fun u hu => (hmass.2 α b vbar (j u) (hS u hu)).1 k L₀ i hi)
      simp only [sum_const, nsmul_eq_mul] at hsum
      calc
        _ = (S.card : ℝ) * ((L₀ : ℝ) *
          (centralPoissonConstant / (poissonCellHeight μ : ℝ))) := by ring
        _ ≤ _ := hsum
    have hno := poisson_noHit_on_sites hμ₀ S E
    have hevent : {x : ι → ℕ | ∀ u ∈ S, x u ∉ E u} =
        {x | ¬∃ u ∈ S, modelHeights α vbar j x u ∈ paperBottom b k L₀ i} := by
      ext x
      simp only [E, modelHeights, Set.mem_setOf_eq, not_exists, not_and]
    rw [hevent] at hno
    exact hno.trans (Real.exp_le_exp.mpr (neg_le_neg hmean))
  · let E : ι → Set ℕ := fun u =>
      {n | (n : ℤ) - siteOffset α vbar (j u) ∈ paperReserve b (poissonCellHeight μ)}
    have hmean : (S.card : ℝ) * centralPoissonConstant ≤
        ∑ u ∈ S, poissonEventMass μ (E u) := by
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (fun u hu => (hmass.2 α b vbar (j u) (hS u hu)).2)
    have hfail := poisson_reserve_failure hμ₀ hτ S E (hτmean.trans hmean)
    simpa only [E, modelHeights, reserveSites, Set.mem_setOf_eq] using
      hfail.trans (div_le_div_of_nonneg_left (by norm_num)
        (show 0 < (S.card : ℝ) * centralPoissonConstant by linarith) hmean)

theorem paper_cell_coverage_coupled_uniform_eventually :
    ∀ᶠ μ : ℝ in atTop, ∀ (Ω ι : Type) [Fintype ι] [DecidableEq ι],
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
  filter_upwards [paper_cell_model_losses_uniform_eventually] with μ hloss
  intro Ω ι _ _ p hp hs Z hmarginal α b vbar j S hS M k L₀ τ hτ hτmean
  have hloss := hloss ι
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
theorem paper_cell_coverage_of_mask_budget_uniform_eventually :
    ∀ᶠ μ : ℝ in atTop, ∀ (Ω ι : Type) [Fintype ι] [DecidableEq ι],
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
  filter_upwards [paper_cell_coverage_coupled_uniform_eventually] with μ hcoverage
  intro Ω ι _ _ p hp hs Z hmarginal α b vbar j S hS M k L₀ τ pout hτ hτmean hmask
  have hcoverage := hcoverage Ω ι
  have h := hcoverage p hp hs Z hmarginal α b vbar j S hS M k L₀ τ hτ hτmean
  have hsum := sum_le_sum hmask
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hcoef : 0 ≤ 1 + ((poissonCellHeight μ / (k + L₀) : ℕ) : ℝ) / τ := by positivity
  have hmaskloss := mul_le_mul_of_nonneg_left hsum hcoef
  nlinarith

#print axioms paper_cell_model_losses_uniform_eventually
#print axioms paper_cell_coverage_coupled_uniform_eventually
#print axioms paper_cell_coverage_of_mask_budget_uniform_eventually
end LambertDigits.Resonance.Geometry.Converse
