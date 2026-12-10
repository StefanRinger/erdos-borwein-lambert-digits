import LambertDigits.Foundations.Analytic.PaperLiteralResidueDeletion

/-! The literal free residue-deletion endpoint with canonical data. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.Correlation.Construction.ComplexGraph LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Foundations.Analytic
open scoped Classical
namespace LambertDigits.Distribution

/-- Paper: as:deletion, the full original complex bin bound
on the actual canonical supplies, including the free ell-residue coordinate.
Source declaration: `LambertDigits.Foundations.Analytic.paperLiteralResidueDeletion`.
-/
theorem literalFreeResidueDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W : ℝ) (hW : 10 ≤ W), ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ) (hh : 0 < h) (hL : 1 ≤ L)
        (hshift : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      ∀ (ℓ : ℕ) [NeZero ℓ] (hlsmall : (ℓ : ℝ) ≤ L ^ (1 / 100 : ℝ)),
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let K := Real.exp (4 * (J : ℝ))
      let bins := paddingBinIndices L η
      let eligible := numericalBinEligible L η
      let data := graphFamily h W L η 0 hh hL (by linarith : 1 ≤ W) hshift
      let hlocal := paperPrimeCanonicalExclusion h W L hh hL (by linarith : 1 ≤ W) hshift
      let hB := paperTraceFamily_residue_bound h W L (graphEligible L η 0)
        hL (by linarith : 1 ≤ W) hlocal
      let hcop := paperTraceFamily_coprime h W L (graphEligible L η 0)
        hL (by linarith : 1 ≤ W) hlocal ℓ (NeZero.pos ℓ) hlsmall
      ∀ (ninput : ℤ → ℕ)
        (literal : ∀ j, Fin (ninput j) → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide ((progressionPrimeModuli data ℓ (literal j i).1 : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (progressionPrimeLaw data hB ℓ).probability
        (fun z => bad j (progressionPrimeOrigin data ℓ hcop z)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let Q := truncatedPaddingSupply L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (x : ℝ), 0 < x → L ^ A ≤ Real.log x →
      let T := fun j : ℤ => x * Real.exp ((j : ℝ) * η)
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (b : ZMod ℓ),
      (∑ j ∈ bins, ‖phasedRawBin P R (eligible j) f g ℓ b h (T j) -
        paperFreeRetainedPhasedBin P R Q η L K W eligible bad j f g ℓ b h (T j)‖) /
        (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) :=
  LambertDigits.Foundations.Analytic.paperLiteralResidueDeletion

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.literalFreeResidueDeletion
