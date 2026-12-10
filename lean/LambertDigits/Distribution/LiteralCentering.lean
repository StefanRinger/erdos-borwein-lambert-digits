import LambertDigits.Foundations.Analytic.LiteralPaperCentering

noncomputable section
namespace LambertDigits.Distribution
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter LambertDigits.Foundations.Analytic
open scoped Classical BigOperators

/-- Paper: as:centering, closed literal absolute complex centering.
Source declaration: `LambertDigits.Foundations.Analytic.literalPaperWeightedCenteringGeneral`.
-/
theorem weightedCenteringGeneral :
    ∃ C : ℝ, 0<C ∧ ∀W:ℝ, 1≤W → ∀ᶠL:ℝ in atTop,
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L^(199/200:ℝ)) W J
      let Q := truncatedPaddingSupply L
      ∀x B₀ η:ℝ, Real.exp (L^(1000:ℝ))≤x → 0≤B₀ → 0<η → η<Real.log 2 →
      ∀f g:ℕ→ℂ, UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      literalSupplyPowers W L f → literalSupplyPowers W L g →
      ∀h ℓ:ℕ, ∀[NeZero ℓ], ∀b:ZMod ℓ,
        0<h → (h:ℝ)≤L^(1/100:ℝ) → (ℓ:ℝ)≤L^(1/100:ℝ) →
        (ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
      ‖(∑j∈paddingBinIndices L η,
        phasedRawBin P (boundedPaddingDivisors Q ⌊100*Real.log L⌋₊)
          (numericalBinEligible L η j) f g ℓ b h (x*Real.exp ((j:ℝ)*η))) -
        (totalPaddingBinMass (primeTupleDivisors P) Q L η:ℂ)*
          (positivePrefix (phasedBasePair f g ℓ b h) ⌊x⌋₊/(x:ℂ))‖ ≤
        C*(paddingTiltNormalizer Q * ∏j,primeHarmonicMass (P j))*
          (η+1/x+(1+B₀)*(ℓ:ℝ)*(1+(h:ℝ))*(2:ℝ)^J*η⁻¹*L^(-1/20:ℝ)) :=
  LambertDigits.Foundations.Analytic.literalPaperWeightedCenteringGeneral

/-- Paper: as:centering, closed literal absolute complex centering.
Source declaration: `LambertDigits.Foundations.Analytic.literalPaperWeightedCentering`.
-/
theorem weightedCentering :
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
          (η+1/x+(1+B₀)*(ℓ:ℝ)*(1+(h:ℝ))*(2:ℝ)^J*η⁻¹*L^(-1/20:ℝ)) :=
  LambertDigits.Foundations.Analytic.literalPaperWeightedCentering

/-- Paper: as:centering, the printed numerical C_j with its exact real normalization.
Source declaration: `LambertDigits.Foundations.Analytic.phasedRawBinEqLiteralCenteredSum`.
-/
theorem centeringBinEqLiteralCenteredSum {J:ℕ} (P:Fin J→Finset ℕ)
    (hp:∀j,∀p∈P j,p.Prime)
    (hd:∀j k,k≠j → Disjoint (P j) (P k))
    (R:Finset ℕ) (eligible:ℕ→ℕ→Prop) (f g:ℕ→ℂ)
    (ℓ:ℕ) [NeZero ℓ] (b:ZMod ℓ) (h:ℕ) (T:ℝ) :
    phasedRawBin P R eligible f g ℓ b h T =
      literalNumericalCenteringBin P R eligible f g ℓ b h T :=
  LambertDigits.Foundations.Analytic.phasedRawBinEqLiteralCenteredSum P hp hd R eligible f g ℓ b h T

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.weightedCenteringGeneral
#print axioms LambertDigits.Distribution.weightedCentering
#print axioms LambertDigits.Distribution.centeringBinEqLiteralCenteredSum
