import LambertDigits.Normality.Divergence.Assumptions

noncomputable section
namespace LambertDigits.Normality.Divergence
/-- Paper: lem:tail (Lemma F.5), exact deterministic consequence of leaving
    the one common exceptional event. -/
theorem actualCommonTailEvent_good {a : ℕ} (d : MStarDataDiv a)
    (B : ℕ) (g : ℕ → ℤ) (Y r n : ℕ)
    (hgood : ¬actualCommonTailEvent d B g Y r n)
    (e : ↥(Finset.Ioc (d.dilationNat Y / 2) (d.dilationNat Y))) :
    |LambertDigits.Digits.Foundation.EntropyTransfer.signedSeriesFarTail g B (LambertDigits.Digits.Foundation.EntropyTransfer.ceilIndex e n)
      (d.truncationLengthNat B Y)| < 1 / (B : ℝ) ^ d.wordLengthNat Y := by
  exact lt_of_not_ge (fun h => hgood ⟨e, h⟩)

end LambertDigits.Normality.Divergence
