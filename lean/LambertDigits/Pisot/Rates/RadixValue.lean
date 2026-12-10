import LambertDigits.Pisot.Rates.RadixDigits
import LambertDigits.Pisot.Parry.Digits

/-! # The greedy remainder at the original radix point

`thm:rate-pisot`: every permitted normalization produces the same
actual sequence after the radix point. The normalization is used only
to identify this sequence, and does not enter any rate constant.
-/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry

namespace LambertDigits.Pisot.Rates

/-- The point whose greedy digits are exactly the digits after the
original radix point of the absolute value. -/
def radixValue (β α : ℝ) : ℝ :=
  (betaMap β)^[normalizationExponent β α] (normalizedValue β α)

theorem radixValue_mem_Ico {β : ℝ} (hβ : 1 < β) (α : ℝ) :
    radixValue β α ∈ Set.Ico (0 : ℝ) 1 :=
  betaMap_iterate_mem_Ico β (normalizedValue_mem_Ico hβ α) _

theorem greedyDigit_radixValue (β α : ℝ) (n : ℕ) :
    greedyDigit β (radixValue β α) n = radixDigit β α n :=
  greedyDigit_iterate β (normalizedValue β α) (normalizationExponent β α) n

theorem greedyWord_radixValue (β α : ℝ) (r n : ℕ) :
    greedyWord β (radixValue β α) r n =
      greedyWord β (normalizedValue β α) r (n + normalizationExponent β α) :=
  greedyWord_iterate β (normalizedValue β α) (normalizationExponent β α) r n

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.radixValue_mem_Ico
#print axioms LambertDigits.Pisot.Rates.greedyDigit_radixValue
#print axioms LambertDigits.Pisot.Rates.greedyWord_radixValue
