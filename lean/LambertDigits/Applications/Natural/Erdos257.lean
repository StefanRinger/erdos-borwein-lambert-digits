import LambertDigits.Applications.Natural.Cothin
import LambertDigits.Applications.Classical.Irrationality

/-! Both necessary reciprocal divergences in the Problem 257 statement.
-/

noncomputable section
open Filter Finset
open LambertDigits.Applications.Classical
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Natural

/-- Paper: rem:erdos257 (Remark 9.10), the first half works in every integer base.
-/
theorem infiniteThinSetIrrational {B : ℕ} (hB : 2 ≤ B)
    (A : Set ℕ) (hA : A.Infinite)
    (hthin : Summable (fun a : ℕ => if a ∈ A then (1 : ℝ) / a else 0)) :
    Irrational (lambertSeries B (setCoefficients A)) := by
  have hc : IsThin (setCoefficients A) := (setCoefficientsThinIff A).mpr hthin
  have hsupp : {a : ℕ | setCoefficients A a ≠ 0} = A := by
    ext a
    by_cases ha : a ∈ A <;> simp [setCoefficients, ha]
  have hinf : Set.Infinite {a : ℕ | setCoefficients A a ≠ 0} := by
    simpa only [hsupp] using hA
  have hsign : EventuallyOneSign (setCoefficients A) := by
    refine Or.inl ⟨0, ?_⟩
    intro a _
    by_cases ha : a ∈ A <;> simp [setCoefficients, ha]
  exact proposition_9_7_ii hB (setCoefficients A) hc hinf hsign

/-- Paper: eq:erdos257-both (Equation 9.4), nonsummability is literal divergence.
-/
theorem reciprocalDivergenceIffTendsto (A : Set ℕ) :
    (¬ Summable (fun a : ℕ => if a ∈ A then (1 : ℝ) / a else 0)) ↔
      Tendsto (fun N : ℕ =>
        ∑ a ∈ range N, if a ∈ A then (1 : ℝ) / a else 0) atTop atTop := by
  apply not_summable_iff_tendsto_nat_atTop_of_nonneg
  intro a
  split_ifs <;> positivity

/-- Paper: rem:erdos257 (Remark 9.10), first half of (9.3) in every base, with no correlation input.
-/
theorem erdos257FirstHalf {B : ℕ} (hB : 2 ≤ B)
    (A : Set ℕ) (hA : A.Infinite)
    (hrat : ∃ r : ℚ, lambertSeries B (setCoefficients A) = (r : ℝ)) :
    Tendsto (fun N : ℕ =>
      ∑ a ∈ range N, if a ∈ A then (1 : ℝ) / a else 0) atTop atTop := by
  apply (reciprocalDivergenceIffTendsto A).mp
  intro hsum
  obtain ⟨r, hr⟩ := hrat
  exact (infiniteThinSetIrrational hB A hA hsum) ⟨r, hr.symm⟩

/-- Paper: eq:erdos257-both (Equation 9.4), both halves for the actual binary Lambert series.
-/
theorem erdos257BothHalves (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (A : Set ℕ) (hA : A.Infinite)
    (hrat : ∃ r : ℚ, erdos257Series A = (r : ℝ)) :
    Tendsto (fun N : ℕ =>
      ∑ a ∈ range N, if a ∈ A then (1 : ℝ) / a else 0) atTop atTop ∧
    Tendsto (fun N : ℕ =>
      ∑ a ∈ range N, if a ∈ Aᶜ then (1 : ℝ) / a else 0) atTop atTop := by
  refine ⟨erdos257FirstHalf (by decide : 2 ≤ 2) A hA hrat, ?_⟩
  have hdiv := (reciprocalDivergenceIffTendsto Aᶜ).mp (by
    intro hsum
    have hirr := thinComplementIrrational hAS Aᶜ hsum
    rw [compl_compl] at hirr
    obtain ⟨r, hr⟩ := hrat
    exact hirr ⟨r, hr.symm⟩)
  convert! hdiv using 1
  funext N
  apply sum_congr rfl
  intro a _
  split_ifs <;> rfl

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.infiniteThinSetIrrational

#print axioms LambertDigits.Applications.Natural.reciprocalDivergenceIffTendsto

#print axioms LambertDigits.Applications.Natural.erdos257FirstHalf

#print axioms LambertDigits.Applications.Natural.erdos257BothHalves
