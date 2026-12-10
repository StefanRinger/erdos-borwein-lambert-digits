import LambertDigits.Foundations.Analytic.PaperFullDeletionReal
import LambertDigits.Foundations.Analytic.PaperResidueSourceDeletion

/-! The complete free-deletion inequality over the unchanged real sources. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: as:deletion, the full sum of complex bin norms
on the original real sources and with the full unrestricted rho cut.
The arbitrary residue deletion is exactly the supplied circuit event.
-/
theorem paperResidueDeletionReal :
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
      ∀ (center : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (center d) j q) →
      let J := primeSupplyCount W L
      let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
      let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
      ∀ (a : ℤ → ℤ) (T : ℤ → ℝ), (∀ j ∈ bins, 0 < T j) →
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (⌊T j⌋₊ : ℝ)) →
      ∀ (gate : ℕ → ℤ → ℤ → Prop)
        (mask : ℤ → ℕ → ℕ → ℤ → Prop) (ξ : ℤ → ℕ → ℕ → ℂ),
      (∀ j ∈ bins, ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R, ‖ξ j d q‖ ≤ 1) →
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      (∑ j ∈ bins, ‖positivePrefix (fun n =>
        freeDeletionMaskedUncutRow P R (eligible j) h gate (mask j) (ξ j) F G (a j + n))
          ⌊T j⌋₊ / (T j : ℂ) -
        positivePrefix (fun n => fullDeletionMaskedRetainedRow P R data.Q η center L K W
          eligible h gate bad j (mask j) (ξ j) F G (a j + n)) ⌊T j⌋₊ / (T j : ℂ)‖) /
        (paddingTiltNormalizer data.Q * ∏ j, primeHarmonicMass (P j)) ≤
      2 * ((2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
        2 * Real.exp (-L ^ (9 / 10 : ℝ))) := by
  obtain ⟨A, hA, C, hC, hsource⟩ := paperResidueSourceDeletion
  refine ⟨A, hA, C, hC, ?_⟩
  intro W Cbins hW hCbins
  filter_upwards [hsource W Cbins hW hCbins, eventually_ge_atTop (1 : ℝ)]
    with L hsource hL
  intro h M B data hP hQ hB rmod _ hcop hmod hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob η K hη hηone hK center eligible hbin
  dsimp only
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let R := boundedPaddingDivisors data.Q ⌊100 * Real.log L⌋₊
  intro a T hT hN gate mask ξ hξ F G hF hG
  let N := fun j : ℤ => ⌊T j⌋₊
  have hprime := paperCenteredPrimeBands_prime (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := paperCenteredPrimeBands_disjoint (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hfinite := fullDeletionComplexSourceSum P hprime hdisjoint R data.Q η center L K W
    eligible h gate bad bins a N mask ξ hξ F G hF hG
  have hreal := realDeletionBinNormsLeFloor bins
    (fun j n => freeDeletionMaskedUncutRow P R (eligible j) h gate (mask j) (ξ j) F G (a j + n))
    (fun j n => fullDeletionMaskedRetainedRow P R data.Q η center L K W eligible h gate
      bad j (mask j) (ξ j) F G (a j + n)) T hT
  have hlo := hsource h M B data hP hQ hB rmod hcop hmod hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob η K hη hηone hK center eligible hbin
    (fun j _ _ => a j + 1) (fun _ => 0) N hN
  have hhi := hsource h M B data hP hQ hB rmod hcop hmod hpool hBL bins hbins ninput literal circuits hc
    bad hbad hprob η K hη hηone hK center eligible hbin
    (fun j d q => a j + 1 + (h*q*d : ℕ)) (fun _ => 0) N hN
  have hSV : 0 ≤ paddingTiltNormalizer data.Q * ∏ j, primeHarmonicMass (P j) :=
    mul_nonneg (paddingTiltNormalizer_pos data.Q).le
      (prod_nonneg (fun j _ => by unfold primeHarmonicMass; positivity))
  have htotal := div_le_div_of_nonneg_right (hreal.trans hfinite) hSV
  rw [add_div] at htotal
  dsimp only at hlo hhi
  linarith only [htotal, hlo, hhi]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperResidueDeletionReal
