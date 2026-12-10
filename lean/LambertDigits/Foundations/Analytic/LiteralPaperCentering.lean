import LambertDigits.Foundations.Analytic.LiteralPaperWeightedCentering
import LambertDigits.Foundations.Analytic.LiteralCenteringExpression
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QuantitativeFinalWindows

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:centering, the literal canonical estimate
for the absolute complex difference of the printed C_j sum and S_0 F(x).
The actual half-open supplies, eta=exp(-J), supply-local rules, progression,
real logarithmic scale and the original SI hypothesis are retained.
The absolute constant is chosen before W and every moving datum.
-/
theorem literalPaperWeightedCentering :
    ∃ C : ℝ, 0<C ∧ ∀W:ℝ, 10≤W → ∀ᶠL:ℝ in atTop,
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
      let Q := truncatedPaddingSupply L
      let η := Real.exp (-(J:ℝ))
      ∀A:ℕ, 1000≤A → ∀x B₀:ℝ, 0<x → L^A≤Real.log x → 1≤B₀ →
      ∀f g:ℕ→ℂ, UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      literalSupplyPowers W L f → literalSupplyPowers W L g →
      ∀h ℓ:ℕ, ∀[NeZero ℓ], ∀b:ZMod ℓ,
        0<h → (h:ℝ)≤L^(1/100:ℝ) → (ℓ:ℝ)≤L^(1/100:ℝ) →
        (ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
      ‖(∑j∈paddingBinIndices L η,
        literalNumericalCenteringBin P (boundedPaddingDivisors Q ⌊100*Real.log L⌋₊)
          (numericalBinEligible L η j) f g ℓ b h (x*Real.exp ((j:ℝ)*η))) -
        (totalPaddingBinMass (primeTupleDivisors P) Q L η:ℂ)*
          (positivePrefix (fun n => if (n:ZMod ℓ)=b then f n*g (n+h) else 0)
            ⌊x⌋₊/(x:ℂ))‖ ≤
        C*(paddingTiltNormalizer Q * ∏j,primeHarmonicMass (P j))*
          (η+1/x+(1+B₀)*(ℓ:ℝ)*(1+(h:ℝ))*(2:ℝ)^J*η⁻¹*L^(-1/20:ℝ)) := by
  obtain ⟨C,hC,hgeneral⟩ := literalPaperWeightedCenteringGeneral
  refine ⟨C,hC,?_⟩
  intro W hW
  have hW1 : 1≤W := by linarith
  filter_upwards [hgeneral W hW1,eventually_paperPrimePoolMasses W hW1,
    eventually_ge_atTop (1:ℝ)] with L hcore hmass hL
  dsimp only
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
  let Q := truncatedPaddingSupply L
  let η := Real.exp (-(J:ℝ))
  intro A hA x B₀ hxp hlog hB f g hf hg hfl hgl h ℓ _ b hh hhs hℓs hSI
  have hpow : L^(1000:ℝ)≤L^A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hL hA
  have hx : Real.exp (L^(1000:ℝ))≤x := by
    simpa only [Real.exp_log hxp] using Real.exp_le_exp.mpr (hpow.trans hlog)
  have hη : 0<η := Real.exp_pos _
  have hηlog : η<Real.log 2 := exp_neg_nat_lt_log_two J hmass.1
  have hb := hcore x B₀ η hx (zero_le_one.trans hB) hη hηlog
    f g hf hg hfl hgl h ℓ b hh hhs hℓs hSI
  have hp := paperCenteredPrimeBands_prime (L^(199/200:ℝ)) W J
  have hd := paperCenteredPrimeBands_disjoint (L^(199/200:ℝ)) W J
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW1)
  dsimp only [J] at hp hd
  simp_rw [phasedRawBinEqLiteralCenteredSum _ hp hd,
    phasedBasePairEqLiteralPrefix] at hb
  exact hb

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalPaperWeightedCentering
