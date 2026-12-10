import LambertDigits.Applications.Natural.Erdos257
import LambertDigits.Applications.Extensions.ThinPisot
import LambertDigits.Pisot.Geometry.PisotAlgebra

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators Topology symmDiff

namespace LambertDigits.Foundations.Analytic

/-- Paper: rem:erdos257 (Remark 9.10), the positive-index and full natural
indicator Lambert series are the same actual number; index zero contributes zero.
-/
theorem setLambertPositiveIndex (B : ℕ) (A : Set ℕ) :
    LambertDigits.Applications.Extensions.thinSetLambertSeries (B : ℝ) A =
      lambertSeries B (setCoefficients A) := by
  unfold LambertDigits.Applications.Extensions.thinSetLambertSeries lambertSeries
  calc
    (∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / ((B : ℝ) ^ (a : ℕ) - 1) else 0) =
      ∑' a : ℕ, if a ∈ A then 1 / ((B : ℝ) ^ a - 1) else 0 :=
        tsum_pnat_eq_tsum_of_eq_zero
          (f := fun a : ℕ => if a ∈ A then 1 / ((B : ℝ) ^ a - 1) else 0)
          (by split_ifs <;> simp)
    _ = _ := by
      apply tsum_congr
      intro a
      by_cases ha : a ∈ A <;> simp [setCoefficients, ha]

/-- Paper: rem:erdos257 (Remark 9.10), the necessary reciprocal divergence
may be restricted to the nonprime elements of the infinite set, in every
integer base. No correlation hypothesis or extra arithmetic input is used.
-/
theorem erdosNonprimeReciprocalDivergence {B : ℕ} (hB : 2 ≤ B)
    (A : Set ℕ) (hA : A.Infinite)
    (hrat : ∃ r : ℚ, lambertSeries B (setCoefficients A) = (r : ℝ)) :
    Tendsto (fun N : ℕ =>
      ∑ a ∈ range N, if a ∈ A ∧ ¬ a.Prime then (1 : ℝ) / a else 0)
      atTop atTop := by
  have hiff :
      (¬ Summable (fun a : ℕ => if a ∈ A ∧ ¬ a.Prime then (1 : ℝ) / a else 0)) ↔
      Tendsto (fun N : ℕ =>
        ∑ a ∈ range N, if a ∈ A ∧ ¬ a.Prime then (1 : ℝ) / a else 0)
        atTop atTop := by
    apply not_summable_iff_tendsto_nat_atTop_of_nonneg
    intro a
    split_ifs <;> positivity
  apply hiff.mp
  intro hnonprime
  let P : Set ℕ := {p | p ∈ A ∧ p.Prime}
  have hdivAll : ¬ Summable (fun a : ℕ => if a ∈ A then (1 : ℝ) / a else 0) :=
    (LambertDigits.Applications.Natural.reciprocalDivergenceIffTendsto A).mpr
      (LambertDigits.Applications.Natural.erdos257FirstHalf hB A hA hrat)
  have hdivP : ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0) := by
    intro hsum
    apply hdivAll
    convert hsum.add hnonprime using 1
    funext a
    by_cases ha : a ∈ A <;> by_cases hp : a.Prime <;>
      simp [P, ha, hp, one_div]
  have hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0) := by
    apply hnonprime.congr
    intro n
    by_cases ha : n ∈ A <;> by_cases hp : n.Prime <;>
      simp [P, Set.mem_symmDiff, ha, hp, one_div]
  have hfield := LambertDigits.Applications.Extensions.thinSetPisotNotMemField
    (B : ℝ) (LambertDigits.Pisot.Geometry.isPisot_natCast B hB) A P (fun _ hp => hp.2) hthin (by
      intro hs
      apply hdivP
      apply hs.congr
      intro p
      by_cases hp : p ∈ P <;> simp [hp])
  obtain ⟨r, hr⟩ := hrat
  apply hfield
  rw [setLambertPositiveIndex, hr]
  exact (IntermediateField.adjoin ℚ ({(B : ℝ)} : Set ℝ)).algebraMap_mem r

end LambertDigits.Foundations.Analytic
