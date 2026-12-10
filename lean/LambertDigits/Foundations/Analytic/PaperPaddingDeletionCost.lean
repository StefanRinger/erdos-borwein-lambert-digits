import LambertDigits.Foundations.Analytic.PaperPaddingKeepLoss
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PaddingCutCost
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.TuplePaddingDeletion

/-! the full positive tuple padding-deletion model on the literal truncated padding supply.
-/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:deletion, the actual padding cut cost retains each positive prime-tuple weight.
-/
theorem eventuallyPaperPositivePaddingCutCost :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (bins : Finset ℤ),
      0 < η → η ≤ 1 → 0 < K →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      ∀ (S : Finset ℕ), S ⊆ data.P →
      (data.residueLaw B hB).average (fun x =>
        positivePrimeWeight S (data.residueOrigin x + site) *
          paddingRejectedMass data.Q D bins η c L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
              positivePrimeNormalizer S * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := eventuallyPaperPaddingKeepLoss
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro η c K h J M B data hQ hB site bins hη hηone hK D hD S hSP
  have hg := paddingRejectedMass_residue_congr data.Q data.primeQ D hD bins η c L K
  have he := data.positive_prime_padding_factor hB S hSP site
    (paddingRejectedMass data.Q D bins η c L K) hg
  rw [he]
  calc
    _ = positivePrimeNormalizer S *
        ((data.residueLaw B hB).average (fun x =>
          paddingRejectedMass data.Q D bins η c L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hb η c K h J M B data hQ site bins hη hηone hK hB D hD)
      (by unfold positivePrimeNormalizer; positivity)

/-- Paper: as:deletion, the actual padding cut cost for a squarefree tuple divisor.
-/
theorem eventuallyPaperTuplePaddingCutCost :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (bins : Finset ℤ),
      0 < η → η ≤ 1 → 0 < K →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      ∀ (d : ℕ), Squarefree d → d.primeFactors.card = J → d.primeFactors ⊆ data.P →
      (data.residueLaw B hB).average (fun x =>
        positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
          paddingRejectedMass data.Q D bins η c L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
              ((2 : ℝ) ^ J / d) * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := eventuallyPaperPositivePaddingCutCost
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro η c K h J M B data hQ hB site bins hη hηone hK D hD d hd hdJ hdP
  simpa only [positivePrimeNormalizer_squarefree d hd, hdJ] using
    hb η c K h J M B data hQ hB site bins hη hηone hK D hD d.primeFactors hdP
/-- Paper: as:deletion, the full normalized product-model padding deletion bound for the actual truncated supply, uniformly in every tuple family and retained set.
-/
theorem eventuallyPaperModelTuplePaddingDeletion :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K → ∀ site : ℤ,
      (data.residueLaw B hB).average (fun x => ∑ d ∈ D,
        positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
          paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
      (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := eventuallyPaperPositivePaddingCutCost
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h J M B data hQ hB P hPeq hprime hdisjoint D hD Q hQsub bins η K c hη hηone hK site
  have heach (d : ℕ) (hmem : d ∈ D) :
      (data.residueLaw B hB).average (fun x =>
        positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
          paddingRejectedMass data.Q Q bins η (c d) L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
      positivePrimeNormalizer d.primeFactors * (C / K + L ^ (-100 : ℝ)) := by
    have hd := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hmem)
    exact hb η (c d) K h J M B data hQ hB site bins hη hηone hK Q hQsub
      d.primeFactors (hd.2.2.trans_eq hPeq)
  rw [(data.residueLaw B hB).average_finset_sum, sum_div]
  calc
    _ ≤ ∑ d ∈ D, positivePrimeNormalizer d.primeFactors * (C / K + L ^ (-100 : ℝ)) :=
      sum_le_sum heach
    _ = (∑ d ∈ D, positivePrimeNormalizer d.primeFactors) * (C / K + L ^ (-100 : ℝ)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (tuple_normalizer_sum_le P hprime hdisjoint D hD)
      (add_nonneg (div_nonneg hC.le hK.le) (Real.rpow_nonneg (by linarith) _))

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperPositivePaddingCutCost
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperTuplePaddingCutCost
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperModelTuplePaddingDeletion
