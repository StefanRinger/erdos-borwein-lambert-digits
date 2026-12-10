import LambertDigits.Pisot.Rates.FiniteLawEntropy
import LambertDigits.Pisot.Parry.GreedyTests

/-! # Arbitrary starting-index laws for actual digit words

The finite alphabet argument allows an arbitrary deterministic start
map, in particular the fixed radix shift used in the paper.
-/

noncomputable section
open Finset LambertDigits.Averages LambertDigits.Pisot.Parry LambertDigits.Pisot.Geometry
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- Actual greedy words have a finite range for every starting-index
map, including the fixed shift past the radix point. -/
theorem greedyWord_finite_range {β x : ℝ} (hβ : 0 ≤ β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (r : ℕ) (start : ℕ → ℕ) :
    (Set.range (fun n => greedyWord β x r (start n))).Finite := by
  apply (greedyAlphabetWords β r).finite_toSet.subset
  rintro w ⟨n, rfl⟩
  exact greedyWord_mem_alphabet hβ hx r (start n)

/-- `lem:itinerary-digits`: a finite-sample itinerary-to-digit
bound for the actual shifted greedy words holds for every law of m.
-/
theorem greedy_entropy_comparison_for_all_laws {α : Type*} [DecidableEq α] [Finite α]
    {β x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (r : ℕ) (start : ℕ → ℕ) (U : ℕ → α) (C : ℝ)
    (h : ∀ S : Sample ℕ,
      S.H U ≤ S.H (fun n => greedyWord β x r (start n)) + C)
    (μ : PMF ℕ) :
    observableEntropy μ U ≤
      observableEntropy μ (fun n => greedyWord β x r (start n)) + C :=
  entropy_comparison_for_all_laws U _ (Set.toFinite _)
    (greedyWord_finite_range hβ hx r start) C h μ

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.greedyWord_finite_range
#print axioms LambertDigits.Pisot.Rates.greedy_entropy_comparison_for_all_laws
