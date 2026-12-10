import LambertDigits.Foundations.Analytic.PaperResidueDeletionCanonical

/-! Literal free deletion including the independent progression residue. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Foundations.Analytic
open scoped Classical
namespace LambertDigits.Distribution

/-- Paper: as:deletion, the full original complex bin
estimate with a free independent progression-residue deletion.
The deletion modulus rmod may be the original progression modulus ell.
Source declaration: `LambertDigits.Foundations.Analytic.paperResidueDeletionPhased`.
-/
theorem freeResidueDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W Cbins : ℝ), 10 ≤ W → 0 ≤ Cbins → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (rmod : ℕ) [NeZero rmod] (hcop : ∀ p ∈ data.P ∪ data.Q, rmod.Coprime p),
      (rmod : ℝ) ≤ Real.exp L →
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (bins : Finset ℤ), (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      ∀ (ninput : ℤ → ℕ) (literal : ∀ j, Fin (ninput j) → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide ((progressionPrimeModuli data rmod (literal j i).1 : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (progressionPrimeLaw data hB rmod).probability
        (fun x => bad j (progressionPrimeOrigin data rmod hcop x)) ≤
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
  LambertDigits.Foundations.Analytic.paperResidueDeletionPhased

/-- Paper: as:deletion, the full original complex bin
estimate with a free independent progression-residue deletion.
The deletion modulus rmod may be the original progression modulus ell.
Source declaration: `LambertDigits.Foundations.Analytic.paperResidueDeletionCanonical`.
-/
theorem canonicalResidueDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (W : ℝ), 10 ≤ W → ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let K := Real.exp (4 * (J : ℝ))
      let bins := paddingBinIndices L η
      let eligible := numericalBinEligible L η
      ∀ (h M B : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (rmod : ℕ) [NeZero rmod] (hcop : ∀ p ∈ data.P ∪ data.Q, rmod.Coprime p),
      (rmod : ℝ) ≤ Real.exp L →
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (ninput : ℤ → ℕ) (literal : ∀ j, Fin (ninput j) → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (circuits : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (circuits j).depth ≤ 6 ∧
        ((circuits j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (circuits j).eval
        (fun i => decide ((progressionPrimeModuli data rmod (literal j i).1 : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (progressionPrimeLaw data hB rmod).probability
        (fun x => bad j (progressionPrimeOrigin data rmod hcop x)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
      ∀ (x : ℝ), 0 < x → L ^ A ≤ Real.log x →
      let T := fun j : ℤ => x * Real.exp ((j : ℝ) * η)
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ),
      (∑ j ∈ bins, ‖phasedRawBin P R (eligible j) f g ℓ b h (T j) -
        paperFreeRetainedPhasedBin P R data.Q η L K W eligible bad j f g ℓ b h (T j)‖) /
        (paddingTiltNormalizer data.Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) :=
  LambertDigits.Foundations.Analytic.paperResidueDeletionCanonical

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.freeResidueDeletion
#print axioms LambertDigits.Distribution.canonicalResidueDeletion
