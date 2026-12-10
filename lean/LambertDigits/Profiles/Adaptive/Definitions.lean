import LambertDigits.Profiles.Adaptive.Smooth
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality

/-! # Literal arithmetic data and series of the profile criterion -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: thm:K (Theorem 8.1), both canonical prime-factor counters. -/
def IsFactorCount (f : ℕ → ℕ) : Prop :=
  f = (ArithmeticFunction.cardDistinctFactors : ℕ → ℕ) ∨
    f = (ArithmeticFunction.cardFactors : ℕ → ℕ)

/-- Paper: thm:K (Theorem 8.1), the literal series starting at n=1. -/
def profileSeries (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, (ψ (f (n + 1)) : ℝ) / (B : ℝ) ^ (n + 1)

/-- Paper: prop:bounded (Proposition F.33), the actual bounded-spread subsequence.
-/
def BoundedSpread (s : ℕ → ℝ) : Prop :=
  ∃ (v : ℕ → ℕ) (C : ℝ), Tendsto v atTop atTop ∧
    ∀ i, s (v i) * Real.sqrt (v i : ℝ) ≤ C

/-- Paper: thm:K (Theorem 8.1), the alternate root-increment criterion. -/
def RootVariationDiverges (ψ : ℕ → ℤ) : Prop :=
  Tendsto (fun v : ℕ => variation ψ v (v + ⌊Real.sqrt (v : ℝ)⌋₊)) atTop atTop

/-- Auxiliary lemma for Paper: thm:K (Theorem 8.1). -/
theorem boundedSubsequenceOfNotTendsto (u : ℕ → ℝ)
    (h : ¬ Tendsto u atTop atTop) :
    ∃ (v : ℕ → ℕ) (C : ℝ), StrictMono v ∧ ∀ i, u (v i) ≤ C := by
  have hn : ¬ ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C ≤ u n :=
    fun hu => h (Filter.tendsto_atTop.mpr hu)
  obtain ⟨C, hC⟩ := not_forall.mp hn
  have hf : ∃ᶠ n : ℕ in atTop, u n < C := by
    simpa only [not_le] using (Filter.not_eventually.mp hC)
  obtain ⟨v, hv, hbound⟩ := Filter.extraction_of_frequently_atTop hf
  exact ⟨v, C, hv, fun i => (hbound i).le⟩

/-- Auxiliary lemma for Paper: thm:K (Theorem 8.1). -/
theorem boundedSpreadOfNotDiverges {s : ℕ → ℝ}
    (h : ¬ SpreadDiverges s) : BoundedSpread s := by
  obtain ⟨v, C, hv, hbound⟩ := boundedSubsequenceOfNotTendsto
    (fun n : ℕ => s n * Real.sqrt (n : ℝ)) h
  exact ⟨v, C, hv.tendsto_atTop, hbound⟩

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.boundedSubsequenceOfNotTendsto
#print axioms LambertDigits.Profiles.Adaptive.boundedSpreadOfNotDiverges
