import LambertDigits.Foundations.Analytic.PaperPaddingFamilyMoments
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPaddingCuts

/-! the sharp actual truncated padding cutoffs, with the the corresponding statement provider closed.
-/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:deletion, the actual truncated padding law loses at most C/K through large bins.
-/
theorem eventuallyPaperFamilyPaddingLargeBinCut :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ (η c K : ℝ) (h J M B : ℕ)
      (data : ProhibitedPrimeFamily h J M), data.Q = truncatedPaddingSupply L →
      ∀ (site : ℤ) (bins : Finset ℤ), 1 ≤ L → 0 < η → η ≤ 1 → 0 < K →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          ∑ j ∈ bins, if K / L < paddingDensity D actualPaddingCoefficient
            (actualPaddingBin η c j) (actualPaddingVertex data.Q) (data.residueOrigin x + site)
            then paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
              (actualPaddingVertex data.Q) (data.residueOrigin x + site) else 0) /
                paddingTiltNormalizer data.Q ≤ C / K := by
  obtain ⟨C, hC, hb⟩ := eventuallyPaperFamilyPaddingBinSquare
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro η c K h J M B data hQ site bins hL hη hηone hK hB D hD
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let μ := data.residueLaw B hB
  let ρ := fun (x : ↥(data.P ∪ data.Q) → Fin B) j => paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
    (actualPaddingVertex data.Q) (data.residueOrigin x + site)
  let w := fun (x : ↥(data.P ∪ data.Q) → Fin B) => (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2
  have hs := μ.weighted_large_bin_cut bins w (fun x => sq_nonneg _) ρ
    (fun x j => actualPaddingDensity_nonneg data.Q D _ _) K L hK hLp
  calc
    _ ≤ ((L / K) * μ.average (fun x => w x * ∑ j ∈ bins, (ρ x j) ^ 2)) /
        paddingTiltNormalizer data.Q :=
      div_le_div_of_nonneg_right hs (paddingTiltNormalizer_pos data.Q).le
    _ = (L / K) * (μ.average (fun x => w x * ∑ j ∈ bins, (ρ x j) ^ 2) /
        paddingTiltNormalizer data.Q) := by ring
    _ ≤ (L / K) * (C / L) := mul_le_mul_of_nonneg_left
      (hb η c h J M B data hQ site bins hL hη hηone hB D hD)
      (div_nonneg hLp.le hK.le)
    _ = C / K := by field_simp

/-- Paper: as:deletion, the two actual padding cutoffs together cost C/K + L^(-100), with no arithmetic input.
-/
theorem eventuallyPaperPaddingKeepLoss :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = truncatedPaddingSupply L →
      ∀ (site : ℤ) (bins : Finset ℤ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          ∑ j ∈ bins, if ¬integerEdgeKeep D actualPaddingCoefficient
            (actualPaddingBin η c j) (actualPaddingVertex data.Q) L K
            (actualPaddingDegreeCut data.Q L) (data.residueOrigin x + site) then
              paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
                (actualPaddingVertex data.Q) (data.residueOrigin x + site) else 0) /
                  paddingTiltNormalizer data.Q ≤ C / K + L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := eventuallyPaperFamilyPaddingLargeBinCut
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventuallyPaperFamilyPaddingDegreeTail,
    eventually_ge_atTop (1 : ℝ)] with L hb ht hL
  intro η c K h J M B data hQ site bins hη hηone hK hB D hD
  let μ := data.residueLaw B hB
  let ρ := fun (x : ↥(data.P ∪ data.Q) → Fin B) j => paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
    (actualPaddingVertex data.Q) (data.residueOrigin x + site)
  let w := fun (x : ↥(data.P ∪ data.Q) → Fin B) => (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2
  let bad := fun (x : ↥(data.P ∪ data.Q) → Fin B) => if ¬actualPaddingDegreeCut data.Q L
    (data.residueOrigin x + site) then (1 : ℝ) else 0
  have hp := fun (x : ↥(data.P ∪ data.Q) → Fin B) => actualPadding_keep_loss data.Q data.primeQ D hD
    (data.residueOrigin x + site) L K η c hη bins
  calc
    _ ≤ (μ.average (fun x => w x *
          ∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) +
        μ.average (fun x => w x * bad x)) / paddingTiltNormalizer data.Q := by
      apply div_le_div_of_nonneg_right _ (paddingTiltNormalizer_pos data.Q).le
      calc
        _ ≤ μ.average (fun x => w x *
            ((∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) + bad x)) := by
          apply μ.average_mono
          intro x
          exact mul_le_mul_of_nonneg_left (hp x) (sq_nonneg _)
        _ = _ := by simp only [FiniteLaw.average, mul_add, sum_add_distrib]
    _ = μ.average (fun x => w x *
          ∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) / paddingTiltNormalizer data.Q +
        μ.average (fun x => w x * bad x) / paddingTiltNormalizer data.Q := add_div _ _ _
    _ ≤ C / K + L ^ (-100 : ℝ) := add_le_add
      (hb η c K h J M B data hQ site bins hL hη hηone hK hB D hD)
      (ht h J M B data hQ hB site)

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperFamilyPaddingLargeBinCut
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperPaddingKeepLoss
