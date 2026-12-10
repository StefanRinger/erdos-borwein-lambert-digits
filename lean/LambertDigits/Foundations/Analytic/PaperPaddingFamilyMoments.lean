import LambertDigits.Foundations.Analytic.PaperPaddingDegreeTail
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualPaddingMarginal

/-! actual truncated padding moments in the full original residue law.
-/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: as:deletion, the full tuple-and-padding residue law has the sharp actual bin-square bound.
-/
theorem eventuallyPaperFamilyPaddingBinSquare :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ (η c : ℝ) (h J M B : ℕ)
      (data : ProhibitedPrimeFamily h J M), data.Q = truncatedPaddingSupply L →
      ∀ (site : ℤ) (bins : Finset ℤ), 1 ≤ L → 0 < η → η ≤ 1 →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          ∑ j ∈ bins, (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
            (actualPaddingVertex data.Q) (data.residueOrigin x + site)) ^ 2) /
              paddingTiltNormalizer data.Q ≤ C / L := by
  obtain ⟨C, hC, hb⟩ := eventuallyPaperActualPaddingBinSquare
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro η c h J M B data hQ site bins hL hη hηone hB D hD
  rw [data.residue_average_padding_squares hB D hD site η c bins]
  have hbQ : ∀ (Q : Finset ℕ), Q = truncatedPaddingSupply L →
      ∀ (hprime : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B)
        (N : (Q → Fin B) → ℤ),
      (∀ z (p : Q), (N z : ZMod p.val) =
        ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      D ⊆ retainedPrimeDivisors Q →
      (FiniteLaw.independent (fun p : Q => uniformResidueLaw B p.val
        (hprime p p.property).pos (hQB p p.property))).average (fun z =>
          (actualPaddingVertex Q (N z)) ^ 2 * ∑ j ∈ bins,
            (paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
              (actualPaddingVertex Q) (N z)) ^ 2) / paddingTiltNormalizer Q ≤ C / L := by
    intro Q hQ hprime hQB N hN hD
    subst Q
    exact hb η c B site bins hη hηone hQB D hD N hN
  apply hbQ data.Q hQ data.primeQ (fun p hp => hB p (mem_union_right _ hp))
    (fun z => data.paddingResidueOrigin z + site) _ hD
  intro z p
  rw [Int.cast_add, data.paddingResidueOrigin_spec z p]

/-- Paper: as:deletion, the full tuple-and-padding residue law has the exact actual degree-tail bound.
-/
theorem eventuallyPaperFamilyPaddingDegreeTail :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ),
      (data.residueLaw B hB).average (fun x =>
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2 *
          if ¬actualPaddingDegreeCut data.Q L (data.residueOrigin x + site) then 1 else 0) /
            paddingTiltNormalizer data.Q ≤ L ^ (-100 : ℝ) := by
  filter_upwards [eventuallyPaperActualPaddingDegreeTail] with L hb
  intro h J M B data hQ hB site
  rw [data.residue_average_padding_degree_tail hB site L]
  have hbQ : ∀ (Q : Finset ℕ), Q = truncatedPaddingSupply L →
      ∀ (hprime : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B)
        (N : (Q → Fin B) → ℤ),
      (∀ z (p : Q), (N z : ZMod p.val) =
        ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.independent (fun p : Q => uniformResidueLaw B p.val
        (hprime p p.property).pos (hQB p p.property))).average (fun z =>
          (actualPaddingVertex Q (N z)) ^ 2 *
            if ¬actualPaddingDegreeCut Q L (N z) then 1 else 0) /
              paddingTiltNormalizer Q ≤ L ^ (-100 : ℝ) := by
    intro Q hQ hprime hQB N hN
    subst Q
    exact hb B site hQB N hN
  apply hbQ data.Q hQ data.primeQ (fun p hp => hB p (mem_union_right _ hp))
    (fun z => data.paddingResidueOrigin z + site)
  intro z p
  rw [Int.cast_add, data.paddingResidueOrigin_spec z p]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperFamilyPaddingBinSquare
#print axioms LambertDigits.Foundations.Analytic.eventuallyPaperFamilyPaddingDegreeTail
