import LambertDigits.Foundations.Analytic.LiteralPaperSupplyGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.UniformMass
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.NumericalBins

/-! both retained-mass bounds for the literal prime supplies.
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:mass, both bounds for the same literal retained
bin mass and the same full padding normalizer, uniformly in every positive bin width.
-/
theorem eventuallyLiteralPaperRetainedMass (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ η : ℝ, 0 < η →
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let Q := truncatedPaddingSupply L
      let V := ∏ j : Fin J, primeHarmonicMass (P j)
      let S := paddingTiltNormalizer Q
      S * V / 2 ≤ totalPaddingBinMass (primeTupleDivisors P) Q L η ∧
        totalPaddingBinMass (primeTupleDivisors P) Q L η ≤ S * V := by
  filter_upwards [eventually_uniform_totalPaddingBinMass,
    eventually_ge_atTop (1 : ℝ)] with L hmass hL
  intro η hη
  dsimp only
  let J := primeSupplyCount W L
  let A := L ^ (199 / 200 : ℝ)
  let P := paperCenteredPrimeBands A W J
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : primeSupplyEndpoint A W J ≤ L :=
    primeSupplyScale_endpoint W L hWp hL
  have hD (d : ℕ) (hd : d ∈ primeTupleDivisors P) :
      0 < d ∧ Real.log (d : ℝ) ≤ 2 * L := by
    have hb := literalPaperTupleDivisorLogBound hA hW hend hd
    exact ⟨hb.1, hb.2.le⟩
  have hb := hmass (primeTupleDivisors P) η hη hD
  rw [← truncatedPaddingSupply_eq_deleted L,
    literalPaperTupleHarmonicMass A W J hA.le hWp.le] at hb
  constructor
  · calc
      _ = (1 / 2 : ℝ) * paddingTiltNormalizer (truncatedPaddingSupply L) *
          (∏ j : Fin J, primeHarmonicMass (P j)) := by ring
      _ ≤ _ := hb.1
  · exact hb.2

/-- Paper: as:mass, the actual finite numerical bin sum
used by centering is exactly the same S_0, with its printed degree cutoff.
-/
theorem literalPaperNumericalBinMass (W L η : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    let J := primeSupplyCount W L
    let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
    let Q := truncatedPaddingSupply L
    (∑ j ∈ paddingBinIndices L η, ∑ d ∈ primeTupleDivisors P,
      ∑ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        if numericalBinEligible L η j d q then
          actualPaddingCoefficient q / (d * q : ℕ) else 0) =
      totalPaddingBinMass (primeTupleDivisors P) Q L η := by
  dsimp only
  apply numericalBin_mass
  · intro d hd
    exact (literalPaperTupleDivisorLogBound
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) hW
      (primeSupplyScale_endpoint W L (zero_lt_one.trans_le hW) hL) hd).1
  · intro p hp
    exact truncatedPaddingSupply_prime hp
  · exact hL

/-- Paper: as:mass, the complete literal supply-and-mass
statement with the original half-open columns, J, eta=exp(-J), strict tuple
logarithm and both retained-mass bounds for the unchanged S and V_*.
-/
theorem literalPaperSuppliesRetainedMass (W : ℝ) (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let Q := truncatedPaddingSupply L
      let η := Real.exp (-(J : ℝ))
      let V := ∏ j : Fin J, primeHarmonicMass (P j)
      let S := paddingTiltNormalizer Q
      (∀ j : Fin J, W ≤ primeHarmonicMass (P j) ∧
        primeHarmonicMass (P j) ≤ 2 * W) ∧
      (∀ d ∈ primeTupleDivisors P, 0 < d ∧ Real.log (d : ℝ) < 2 * L) ∧
      S * V / 2 ≤ totalPaddingBinMass (primeTupleDivisors P) Q L η ∧
        totalPaddingBinMass (primeTupleDivisors P) Q L η ≤ S * V := by
  have hW1 : 1 ≤ W := by linarith
  have hWp : 0 < W := by linarith
  filter_upwards [eventuallyLiteralPaperColumnMasses W hWp,
    eventuallyLiteralPaperRetainedMass W hW1,
    eventually_ge_atTop (1 : ℝ)] with L hcolumns hmass hL
  dsimp only at hcolumns hmass ⊢
  refine ⟨hcolumns, ?_, hmass _ (Real.exp_pos _)⟩
  intro d hd
  exact literalPaperTupleDivisorLogBound
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) hW1
    (primeSupplyScale_endpoint W L hWp hL) hd

#print axioms eventuallyLiteralPaperRetainedMass
#print axioms literalPaperNumericalBinMass
#print axioms literalPaperSuppliesRetainedMass
end LambertDigits.Foundations.Analytic
