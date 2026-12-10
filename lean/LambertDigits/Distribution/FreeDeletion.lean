import LambertDigits.Foundations.Analytic.PaperFreeDeletionPhased

/-! Literal free deletion with full padding density and real source scales. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Foundations.Analytic
open scoped Classical
namespace LambertDigits.Distribution

/-- Paper: as:deletion, original phased bins, full rho,
free residue deletions, and the sum of all bin norms at real sources.
Source declaration: `LambertDigits.Foundations.Analytic.paperFreeDeletionPhased`.
-/
theorem freeDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W Cbins : ℝ), 10 ≤ W → 0 ≤ Cbins → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (bins : Finset ℤ), (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      ∀ (ninput : ℤ → ℕ) (literal : ∀ j, Fin (ninput j) → ↥(data.P ∪ data.Q) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide (((literal j i).1.val : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (data.residueLaw B hB).probability
        (fun x => bad j (data.residueOrigin x)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      ∀ (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
      ∀ (T : ℤ → ℝ), (∀ j ∈ bins, 0 < T j) →
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (⌊T j⌋₊ : ℝ)) →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ),
      (∑ j ∈ bins, ‖phasedRawBin P R (eligible j) f g ℓ b h (T j) -
        paperFreeRetainedPhasedBin P R data.Q η L K W eligible bad j f g ℓ b h (T j)‖) /
        (paddingTiltNormalizer data.Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) :=
  LambertDigits.Foundations.Analytic.paperFreeDeletionPhased

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.freeDeletion
