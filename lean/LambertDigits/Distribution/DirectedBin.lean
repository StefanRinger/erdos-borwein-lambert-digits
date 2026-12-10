import LambertDigits.Foundations.Analytic.PaperDirectedBinUniform

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.Foundations.Analytic
open scoped Classical
namespace LambertDigits.Distribution

/-- Paper: as:directed, the natural-cutoff intermediate for the original complex retained bin.
Source declaration: LambertDigits.Foundations.Analytic.paperDirectedBinNatUniform.
-/
theorem directedBinNat :
    ∃ C₃ : ℝ, 0<C₃ ∧ ∃ A : ℕ, 1000≤A ∧
      ∀ (W : ℝ) (hW : 1≤W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0<h) (hl : 0<l)
        (hshift : (h:ℝ)≤L^(1/100:ℝ))
        (hlsmall : (l:ℝ)≤L^(1/100:ℝ)) (hL : 1≤L)
        (η : ℝ), 0<η → η≤1 →
      ∀ (j : ℤ) (ξ : ℕ→ℕ→ℂ), (∀d q,‖ξ d q‖≤1) →
      ∀ (F G : ℤ→ℂ), (∀n,‖F n‖≤1) → (∀n,‖G n‖≤1) →
      ∀ (N : ℕ), Real.exp (L^A/2)≤(N:ℝ) →
        ‖positivePrefix (fun n => ∑ e : paperDirectedEdges W L,
          paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
            ((n:ℤ)+paperDirectedStep h W L η j hh hL hW hshift e)) N / (N:ℂ)‖ ≤
          2*paddingTiltNormalizer (truncatedPaddingSupply L)*
            Real.exp (4*primeSupplyCount W L)*(C₃*Real.sqrt W)^primeSupplyCount W L/L +
              3*Real.exp (-L) :=
  LambertDigits.Foundations.Analytic.paperDirectedBinNatUniform

/-- Paper: as:directed, the full original complex retained bin over its real source T.
Source declaration: LambertDigits.Foundations.Analytic.paperDirectedBinUniform.
-/
theorem directedBin :
    ∃ C₃ : ℝ, 0<C₃ ∧ ∃ A : ℕ, 1000≤A ∧
      ∀ (W : ℝ) (hW : 1≤W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0<h) (hl : 0<l)
        (hshift : (h:ℝ)≤L^(1/100:ℝ))
        (hlsmall : (l:ℝ)≤L^(1/100:ℝ)) (hL : 1≤L)
        (η : ℝ), 0<η → η≤1 →
      ∀ (j : ℤ) (ξ : ℕ→ℕ→ℂ), (∀d q,‖ξ d q‖≤1) →
      ∀ (F G : ℤ→ℂ), (∀n,‖F n‖≤1) → (∀n,‖G n‖≤1) →
      ∀ (T : ℝ), Real.exp (L^A)≤T →
        ‖paperDirectedBinValue h l b W L η j hh hL hW hshift ξ F G T‖ ≤
          2*paddingTiltNormalizer (truncatedPaddingSupply L)*
            Real.exp (4*primeSupplyCount W L)*(C₃*Real.sqrt W)^primeSupplyCount W L/L +
              3*Real.exp (-L) :=
  LambertDigits.Foundations.Analytic.paperDirectedBinUniform

/-- Paper: as:directed, the exact L-scaled original directed block.
Source declaration: LambertDigits.Foundations.Analytic.paperDirectedBlockEqEdges.
-/
theorem directedBlockIdentity (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0<h) (hL : 1≤L) (hW : 1≤W) (hshift : (h:ℝ)≤L^(1/100:ℝ))
    (ξ : ℕ→ℕ→ℂ) (F G : ℤ→ℂ) (t : ℕ) :
    paperDirectedPaddingBlock h l b W L η j hh hL hW hshift ξ F G (t+1) =
      (L:ℂ)*paperEdgeBlockSum univ
        (paperDirectedStep h W L η j hh hL hW hshift)
        (fun e n => paperDirectedEdge h l b W L η j hh hL hW hshift ξ F G e n
          ((n:ℤ)+paperDirectedStep h W L η j hh hL hW hshift e))
        ⌈Real.exp (103*L)⌉₊ t :=
  LambertDigits.Foundations.Analytic.paperDirectedBlockEqEdges h l b W L η j hh hL hW hshift ξ F G t

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.directedBinNat
#print axioms LambertDigits.Distribution.directedBin
#print axioms LambertDigits.Distribution.directedBlockIdentity
