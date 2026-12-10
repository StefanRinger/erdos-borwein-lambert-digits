import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.TruncatedAnticoncentration
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPaddingResidues

/-! the sharp C/L bin moment for the actual truncated Paper padding supply.
-/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:anticoncentration and as:deletion,
the actual residue law inherits the sharp C/L moment of the exact truncated supply.
-/
theorem eventuallyPaperPaddingResidueBinSquare :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c : ℝ) (B : ℕ) (site : ℤ) (bins : Finset ℤ), 0 < η → η ≤ 1 →
      ∀ hQB : ∀ p ∈ truncatedPaddingSupply L, p ≤ B,
      (FiniteLaw.independent (fun p : truncatedPaddingSupply L =>
        uniformResidueLaw B p.val (truncatedPaddingSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            paddingTiltWeight _ (paddingResidueAvailable _ B site z) *
              ∑ j ∈ bins, (literalPaddingBinMass _ (paddingResidueAvailable _ B site z) η c j) ^ 2) /
                paddingTiltNormalizer (truncatedPaddingSupply L) ≤ C / L := by
  obtain ⟨C,hC,L₀,_hL₀,hbound⟩ := truncatedPaddingAnticoncentration
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL
  intro η c B site bins hη hηone hQB
  simp_rw [← paddingBinMass_eq_literal (truncatedPaddingSupply L)
    (fun p hp => truncatedPaddingSupply_prime hp)]
  rw [padding_residue_tilt (truncatedPaddingSupply L) B
    (fun p hp => (truncatedPaddingSupply_prime hp).two_le) hQB site
    (fun a => ∑ j ∈ bins, (paddingBinMass (truncatedPaddingSupply L) a η c j) ^ 2)]
  exact hbound L hL η c bins hη hηone

/-- Paper: as:deletion, actual integer-lift bin densities,
including every restricted padding-divisor set, have the same sharp C/L moment.
-/
theorem eventuallyPaperActualPaddingBinSquare :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c : ℝ) (B : ℕ) (site : ℤ) (bins : Finset ℤ), 0 < η → η ≤ 1 →
      ∀ (hQB : ∀ p ∈ truncatedPaddingSupply L, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors (truncatedPaddingSupply L) →
      ∀ N : (truncatedPaddingSupply L → Fin B) → ℤ,
      (∀ z (p : truncatedPaddingSupply L),
        (N z : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.independent (fun p : truncatedPaddingSupply L =>
        uniformResidueLaw B p.val (truncatedPaddingSupply_prime p.property).pos
          (hQB p p.property))).average (fun z =>
            (actualPaddingVertex (truncatedPaddingSupply L) (N z)) ^ 2 *
              ∑ j ∈ bins, (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
                (actualPaddingVertex (truncatedPaddingSupply L)) (N z)) ^ 2) /
                  paddingTiltNormalizer (truncatedPaddingSupply L) ≤ C / L := by
  obtain ⟨C,hC,hb⟩ := eventuallyPaperPaddingResidueBinSquare
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with L hb
  intro η c B site bins hη hηone hQB D hD N hN
  let Q := truncatedPaddingSupply L
  let μ := FiniteLaw.independent (fun p : Q =>
    uniformResidueLaw B p.val (truncatedPaddingSupply_prime p.property).pos (hQB p p.property))
  calc
    _ ≤ μ.average (fun z => paddingTiltWeight Q (paddingResidueAvailable Q B site z) *
        ∑ j ∈ bins, (literalPaddingBinMass Q (paddingResidueAvailable Q B site z) η c j) ^ 2) /
          paddingTiltNormalizer Q := by
      apply div_le_div_of_nonneg_right _ (paddingTiltNormalizer_pos Q).le
      apply μ.average_mono
      intro z
      rw [actualPaddingVertex_sq, actualPaddingWeight_lift Q B site z (N z) (hN z)]
      apply mul_le_mul_of_nonneg_left _ (paddingTiltWeight_pos Q _).le
      apply sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (actualPaddingDensity_nonneg Q D (actualPaddingBin η c j) (N z))
      exact (actualPaddingDensity_le_integerBin Q D hD (N z) η c j).trans_eq
        (actualPaddingBin_lift Q (fun _ hp => truncatedPaddingSupply_prime hp)
          B site z (N z) (hN z) η c j hη)
    _ ≤ C / L := hb η c B site bins hη hηone hQB

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperPaddingResidueBinSquare
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperActualPaddingBinSquare
