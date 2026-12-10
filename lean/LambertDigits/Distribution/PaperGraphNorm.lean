import LambertDigits.Foundations.Analytic.PaperGraphCompressionTail

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.Foundations.Analytic
open scoped Classical
namespace LambertDigits.Distribution
variable (h l b : ℕ) (W L η : ℝ) (j : ℤ)
    (hh : 0 < h) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hshift : (h : ℝ) ≤ L ^ (1/100 : ℝ))
    (ξ : ℕ → ℕ → ℂ) (arithmeticOrigin progressionOrigin : ℤ)

/-- Paper: as:norm. Source declaration: `LambertDigits.Foundations.Analytic.paperHermitianOperatorNorm`.
-/
theorem paperGraphOperatorNorm (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (d : graphTuples W L) :
    ‖matrixOperator (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
      arithmeticOrigin progressionOrigin d)‖ ≤ 2 * Real.exp (4*primeSupplyCount W L) :=
  LambertDigits.Foundations.Analytic.paperHermitianOperatorNorm h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin hξ d

/-- Paper: as:norm. Source declaration: `LambertDigits.Foundations.Analytic.paperHermitianSquareSum`.
-/
theorem paperGraphSquareSum (hξ : ∀ d q, ‖ξ d q‖ ≤ 1)
    (hV : ∀ i : Fin (primeSupplyCount W L),
      primeHarmonicMass (paperCenteredPrimeBands (L^(199/200:ℝ)) W
        (primeSupplyCount W L) i) ≤ 2*W)
    (v : EuclideanSpace ℂ (Fin ⌈Real.exp (103*L)⌉₊))
    (hv : coordinateProjection (paperGraphDegreeKeep W L arithmeticOrigin) v = v) :
    (∑ d : graphTuples W L,
      ‖matrixOperator (paperHermitianMatrix h l b W L η j hh hL hW hshift ξ
        arithmeticOrigin progressionOrigin d) v‖ ^ 2) ≤
      4 * (Real.exp (4*primeSupplyCount W L)) ^ 2 *
        (8*W) ^ primeSupplyCount W L * ‖v‖ ^ 2 :=
  LambertDigits.Foundations.Analytic.paperHermitianSquareSum h l b W L η j hh hL hW hshift ξ arithmeticOrigin progressionOrigin hξ hV v hv

/-- Paper: as:norm. Source declaration: `LambertDigits.Foundations.Analytic.paperGraphCompressionTail`.
-/
theorem paperGraphCompressionTail :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W), ∀ᶠ L : ℝ in atTop,
      ∀ (h l b : ℕ) (hh : 0 < h) (hl : 0 < l)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ))
        (hlsmall : (l : ℝ) ≤ L ^ (1 / 100 : ℝ)) (hL : 1 ≤ L)
        (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (j : ℤ) (ξ : ℕ → ℕ → ℂ), (∀ d q, ‖ξ d q‖ ≤ 1) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
        uniformAverage (fun x : Fin N =>
          if Real.exp (4 * primeSupplyCount W L) *
              (C₃ * Real.sqrt W) ^ primeSupplyCount W L <
            ‖paperGraphCompression h l b W L η j hh hL hW hshift ξ
              (a + (x.val : ℤ)) (a + (x.val : ℤ))‖
          then (1:ℝ) else 0) ≤ Real.exp (-(2 * ⌊L⌋₊ : ℕ)) :=
  LambertDigits.Foundations.Analytic.paperGraphCompressionTail 

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.paperGraphOperatorNorm
#print axioms LambertDigits.Distribution.paperGraphSquareSum
#print axioms LambertDigits.Distribution.paperGraphCompressionTail
