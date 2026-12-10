import LambertDigits.Foundations.Analytic.LiteralParametricBudget

noncomputable section
open Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:parametric, the three printed deletion terms and rare remainder share the exact exp(-J) scale.
-/
theorem literalParametricDeletionScale (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      (2 : ℝ)^J * (C / Real.exp (4 * (J : ℝ)) + L^(-100 : ℝ) +
        Real.exp (-2*W*J)) + 2*Real.exp (-L^(9/10 : ℝ)) ≤
          (C+4)*Real.exp (-(J : ℝ)) := by
  have hW1 : 1 ≤ W := by linarith
  filter_upwards [eventually_rare_error_saving W hW1,
    eventually_ge_atTop (1 : ℝ)] with L hr hL
  exact quantitative_deletion_small L W C (primeSupplyCount W L) hL hW1 hC
    (primeSupplyCount_final_budget L W hL hW1) hr

/-- Paper: eq:as-parametric (equation (the corresponding statement)), the full printed scalar error budget has the claimed exp(-J) scale, before any weakening of the exponent.
-/
theorem literalParametricDisplayScale (W Cdel Cgraph : ℝ)
    (hW : 10 ≤ W) (hCdel : 0 ≤ Cdel) (hCgraph : 0 ≤ Cgraph)
    (hchoice : Real.exp 5 * (Cgraph / Real.sqrt W) ≤ Real.exp (-1)) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (A : ℕ), A ≠ 0 → ∀ (x B₀ : ℝ), Real.exp (L^A) ≤ x → 0 ≤ B₀ →
      ∀ (h ℓ : ℕ), (h : ℝ) ≤ L^(1/100 : ℝ) → (ℓ : ℝ) ≤ L^(1/100 : ℝ) →
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      η + 1/x + (1+B₀)*(ℓ : ℝ)*(1+(h : ℝ))*(2 : ℝ)^J*η⁻¹*L^(-1/20 : ℝ) +
        (2 : ℝ)^J*(Cdel/Real.exp (4*(J : ℝ)) + L^(-100 : ℝ) + Real.exp (-2*W*J)) +
        2*Real.exp (-L^(9/10 : ℝ)) +
        Real.exp (4*(J : ℝ))*η⁻¹*(Cgraph/Real.sqrt W)^J ≤
          (Cdel+10+3*B₀)*η := by
  filter_upwards [literalParametricDeletionScale W Cdel hW hCdel,
    eventually_ge_atTop (1 : ℝ)] with L hd hL
  intro A hA x B₀ hx hB h ℓ hh hℓ
  dsimp only
  have hc := literalParametricCenteringScale L W h ℓ hL hW hh hℓ
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+B₀ by positivity)
  have hx' := reciprocal_cutoff_saving L W x A hL (by linarith) hA hx
  have hs := literalParametricSpectralScale Cgraph W (primeSupplyCount W L)
    hCgraph (by linarith) hchoice
  dsimp only at hd
  nlinarith only [hc',hx',hs,hd]

/-- Paper: eq:as-parametric (equation (the corresponding statement)), the floor loss is exactly at most exp(1), with the printed tau=1/(1200W).
-/
theorem literalParametricExactPowerSaving (L W : ℝ) (hL : 1 ≤ L) (hW : 0 < W) :
    Real.exp (-(primeSupplyCount W L : ℝ)) ≤
      Real.exp 1 * L ^ (-(1/(1200*W)) : ℝ) :=
  primeSupplyCount_saving L W hL hW

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalParametricDeletionScale
#print axioms LambertDigits.Foundations.Analytic.literalParametricDisplayScale
#print axioms LambertDigits.Foundations.Analytic.literalParametricExactPowerSaving
