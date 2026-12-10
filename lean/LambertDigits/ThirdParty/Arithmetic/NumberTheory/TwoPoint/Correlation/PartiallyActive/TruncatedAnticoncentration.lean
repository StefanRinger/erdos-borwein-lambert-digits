/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.TruncatedSmallBall
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingLiteralBins

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: as:anticoncentration (Lemma E.7), all finite collections of the actual bins. -/
theorem truncatedPaddingAnticoncentration :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, Real.exp 1 ≤ L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L → ∀ (η c : ℝ) (B : Finset ℤ), 0 < η → η ≤ 1 →
        (paddingAvailableLaw (truncatedPaddingSupply L)
          (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).average (fun a =>
            ∑ j ∈ B, (paddingBinMass (truncatedPaddingSupply L) a η c j) ^ 2) ≤ C / L := by
  obtain ⟨C, hC, L₀, hL₀, hsmall⟩ := truncatedPaddingSmallBall
  exact ⟨C, hC, L₀, hL₀, fun L hL η c B hη hη1 =>
    (padding_bin_square_small_ball _ _ η c hη hη1 B).trans (hsmall L hL)⟩

/-- Paper: as:anticoncentration (Lemma E.7), the bin grid has finite support before averaging. -/
theorem paddingBinSquareFiniteSupport (Q : Finset ℕ) (η c : ℝ) :
    ∃ B : Finset ℤ, ∀ a : Q → Bool,
      (∑' j : ℤ, (paddingBinMass Q a η c j) ^ 2) =
        ∑ j ∈ B, (paddingBinMass Q a η c j) ^ 2 := by
  let B : Finset ℤ := univ.image (fun b : Q → Bool => paddingBin η c (paddingLog Q b))
  refine ⟨B, fun a => ?_⟩
  apply tsum_eq_sum
  intro j hj
  have hz : paddingBinMass Q a η c j = 0 := by
    unfold paddingBinMass FiniteLaw.probability FiniteLaw.average
    apply sum_eq_zero
    intro b hb
    have hne : paddingBin η c (paddingLog Q b) ≠ j := by
      intro he
      exact hj (mem_image.mpr ⟨b, mem_univ _, he⟩)
    simp [hne]
  rw [hz]
  norm_num

/-- Paper: as:anticoncentration (Lemma E.7), the complete bin sum under the tilted product law. -/
theorem truncatedPaddingAnticoncentrationAllBins :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, Real.exp 1 ≤ L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L → ∀ (η c : ℝ), 0 < η → η ≤ 1 →
        (paddingAvailableLaw (truncatedPaddingSupply L)
          (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).average (fun a =>
            ∑' j : ℤ, (paddingBinMass (truncatedPaddingSupply L) a η c j) ^ 2) ≤ C / L := by
  obtain ⟨C, hC, L₀, hL₀, hbound⟩ := truncatedPaddingAnticoncentration
  refine ⟨C, hC, L₀, hL₀, fun L hL η c hη hη1 => ?_⟩
  obtain ⟨B, hB⟩ := paddingBinSquareFiniteSupport (truncatedPaddingSupply L) η c
  simp_rw [hB]
  exact hbound L hL η c B hη hη1

/-- Paper: as:anticoncentration (Lemma E.7), literal normalization by the partition function `S`. -/
theorem paddingNormalizedTiltAverage (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : (Q → Bool) → ℝ) :
    (paddingOriginalLaw Q hQ).average (fun a =>
      paddingTiltWeight Q a / paddingTiltNormalizer Q * F a) =
        (paddingAvailableLaw Q hQ).average F := by
  have he : (fun a => paddingTiltWeight Q a / paddingTiltNormalizer Q * F a) =
      (fun a => (paddingTiltWeight Q a * F a) * (paddingTiltNormalizer Q)⁻¹) := by
    funext a
    ring
  rw [he, FiniteLaw.average_mul_const, padding_tilt_average]
  have hp := (paddingTiltNormalizer_pos Q).ne'
  field_simp

/-- Paper: as:anticoncentration (Lemma E.7), exact `E[(w/S) Σ ρ_j²] ≤ C/L` with no degree cutoff. -/
theorem truncatedPaddingTiltedAnticoncentration :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, Real.exp 1 ≤ L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L → ∀ (η c : ℝ), 0 < η → η ≤ 1 →
        (paddingOriginalLaw (truncatedPaddingSupply L)
          (fun _ hp => (truncatedPaddingSupply_prime hp).two_le)).average (fun a =>
            paddingTiltWeight (truncatedPaddingSupply L) a /
              paddingTiltNormalizer (truncatedPaddingSupply L) *
                ∑' j : ℤ, (paddingBinMass (truncatedPaddingSupply L) a η c j) ^ 2) ≤ C / L := by
  obtain ⟨C, hC, L₀, hL₀, hbound⟩ := truncatedPaddingAnticoncentrationAllBins
  refine ⟨C, hC, L₀, hL₀, fun L hL η c hη hη1 => ?_⟩
  rw [paddingNormalizedTiltAverage]
  exact hbound L hL η c hη hη1

#print axioms truncatedPaddingAnticoncentration
#print axioms paddingBinSquareFiniteSupport
#print axioms truncatedPaddingAnticoncentrationAllBins
#print axioms paddingNormalizedTiltAverage
#print axioms truncatedPaddingTiltedAnticoncentration

end LambertDigits.Correlation.Construction
