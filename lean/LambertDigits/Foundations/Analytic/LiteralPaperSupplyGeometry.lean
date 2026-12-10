import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.PaperPrimeGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeTupleMass

/-! the exact supply geometry and harmonic tuple mass.
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical BigOperators

/-- Paper: as:mass, the literal finite divisor family inherits
the strict original logarithmic bound, including the empty-column product.
-/
theorem literalPaperTupleDivisorLogBound {A W L : ℝ} {J : ℕ}
    (hA : 0 < A) (hW : 1 ≤ W) (hend : primeSupplyEndpoint A W J ≤ L)
    {d : ℕ} (hd : d ∈ primeTupleDivisors (paperCenteredPrimeBands A W J)) :
    0 < d ∧ Real.log (d : ℝ) < 2 * L := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  constructor
  · exact prod_pos fun j _ =>
      (paperCenteredPrimeBands_prime A W J j _ (x j).property).pos
  · exact paperPrimeTupleLogBound hA hW hend x

/-- Paper: as:mass, each actual half-open paper column has
its full harmonic mass between W and 2W, on the printed J-scale.
-/
theorem eventuallyLiteralPaperColumnMasses (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      ∀ j : Fin J, W ≤ primeHarmonicMass (P j) ∧
        primeHarmonicMass (P j) ≤ 2 * W := by
  obtain ⟨A₀, _, hmass⟩ := paperCenteredPrimeSupply_masses modFiveThetaInput W hW
  have hlarge := (tendsto_rpow_atTop
    (show (0 : ℝ) < 199 / 200 by norm_num)).eventually (eventually_ge_atTop A₀)
  filter_upwards [hlarge] with L hL
  dsimp only
  intro j
  exact hmass (L ^ (199 / 200 : ℝ)) hL j.val

/-- Paper: as:mass, the actual finite tuple-divisor mass
is exactly the product V_* of the actual half-open column masses.
-/
theorem literalPaperTupleHarmonicMass (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    (∑ d ∈ primeTupleDivisors (paperCenteredPrimeBands A W J), 1 / (d : ℝ)) =
      ∏ j : Fin J, primeHarmonicMass (paperCenteredPrimeBands A W J j) := by
  simpa only [primeHarmonicMass_eq_sum] using
    primeTupleDivisors_mass (paperCenteredPrimeBands A W J)
      (paperCenteredPrimeBands_prime A W J)
      (paperCenteredPrimeBands_disjoint A W J hA hW)

#print axioms literalPaperTupleDivisorLogBound
#print axioms eventuallyLiteralPaperColumnMasses
#print axioms literalPaperTupleHarmonicMass
end LambertDigits.Foundations.Analytic
