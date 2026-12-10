import LambertDigits.Foundations.Analytic.LiteralParametricCorrelationLocal
import LambertDigits.Foundations.Analytic.FullSIToCenteringPieces

noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:parametric and eq:as-parametric (Proposition E.3 and
equation (the corresponding statement)), the original fixed-eta correlation estimate with power
rules only on the actual finite prime supplies and the exact printed exponent.
-/
theorem literalParametricCorrelation :
    ∃ (A : ℕ) (W C : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧ 0 < C ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (x B0 : ℝ), 0 < x → L^A ≤ Real.log x → 1 ≤ B0 →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      literalSupplyPowers W L f → literalSupplyPowers W L g →
      ∀ (h ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ),
      0 < h → (h:ℝ) ≤ L^(1/100:ℝ) → (ℓ:ℝ) ≤ L^(1/100:ℝ) →
      let η := Real.exp (-(primeSupplyCount W L:ℝ))
      (ShortIntervalCondition B0 L x η f ∨ ShortIntervalCondition B0 L x η g) →
      let F := positivePrefix
        (fun n => if (n:ZMod ℓ)=b then f n*g (n+h) else 0) ⌊x⌋₊/(x:ℂ)
      ‖F‖ ≤ C*(1+B0)*η ∧
        ‖F‖ ≤ C*Real.exp 1*(1+B0)*L^(-(1/(1200*W)):ℝ) := by
  obtain ⟨A,W,C,hA,hW,hC,hlocal⟩ := literalParametricCorrelationLocal
  have hW1 : 1 ≤ W := by linarith
  refine ⟨A,W,C,hA,hW,hC,?_⟩
  filter_upwards [hlocal,literalFullSIImpliesPieceSI W hW1,
    eventually_primeSupplyCount_pos W (by linarith)] with L hb hsi hJ
  intro x B0 hx hxlog hB f g hf hg hfl hgl h ℓ _ b hh hshift hℓ
  dsimp only
  intro hSI
  apply hb x B0 hx hxlog hB f g hf hg hfl hgl h ℓ b hh hshift hℓ
  have hη : 0 < Real.exp (-(primeSupplyCount W L:ℝ)) := Real.exp_pos _
  have hηlog := exp_neg_nat_lt_log_two (primeSupplyCount W L) hJ
  rcases hSI with hleft | hright
  · exact Or.inl (hsi x B0 _ hx.le hη hηlog f hleft)
  · exact Or.inr (hsi x B0 _ hx.le hη hηlog g hright)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalParametricCorrelation
