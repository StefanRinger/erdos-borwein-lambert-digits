import LambertDigits.Foundations.Analytic.LiteralParametricCorrelationLocal

noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:parametric and eq:as-parametric (Proposition E.3 and
equation (the corresponding statement)), all absolute choices precede the real scale, both functions,
the integer progression residue and every allowed shift and modulus.
-/
theorem literalParametricThresholdLocal :
    ∃ (A : ℕ) (W C L0 : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧ 0 < C ∧ 1 ≤ L0 ∧
      ∀ (L : ℝ), L0 ≤ L →
      ∀ (x B0 : ℝ), 0 < x → L^A ≤ Real.log x → 1 ≤ B0 →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      literalSupplyPowers W L f → literalSupplyPowers W L g →
      ∀ (h ℓ : ℕ), 1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) →
      1 ≤ ℓ → (ℓ:ℝ) ≤ L^(1/100:ℝ) → ∀ (b : ℤ),
      let η := Real.exp (-(primeSupplyCount W L:ℝ))
      (LiteralCenteringPieceSI W L x B0 η f ∨ LiteralCenteringPieceSI W L x B0 η g) →
      let F := positivePrefix
        (fun n => if (n:ZMod ℓ)=(b:ZMod ℓ) then f n*g (n+h) else 0) ⌊x⌋₊/(x:ℂ)
      ‖F‖ ≤ C*(1+B0)*η ∧
        ‖F‖ ≤ C*Real.exp 1*(1+B0)*L^(-(1/(1200*W)):ℝ) := by
  obtain ⟨A,W,C,hA,hW,hC,heventual⟩ := literalParametricCorrelationLocal
  obtain ⟨L1,hL1⟩ := eventually_atTop.mp heventual
  refine ⟨A,W,C,max 1 L1,hA,hW,hC,le_max_left _ _,?_⟩
  intro L hL x B0 hx hxlog hB f g hf hg hfl hgl h ℓ hh hshift hℓ hℓsmall b
  letI : NeZero ℓ := ⟨by omega⟩
  exact hL1 L ((le_max_right _ _).trans hL) x B0 hx hxlog hB f g hf hg
    hfl hgl h ℓ (b:ZMod ℓ) (by omega) hshift hℓsmall

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalParametricThresholdLocal
