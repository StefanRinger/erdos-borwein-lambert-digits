import LambertDigits.Foundations.Analytic.PaperFreeRareRowSum
import LambertDigits.Foundations.Analytic.FreeDeletionShiftedRow

/-! The free numerical rare row under the literal truncated prime law. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the complete positive numerical
row is bounded for every rare event, before summing over bins.
-/
theorem paperFreeModelRow (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (bad : ℤ → Prop),
      (data.residueLaw B hB).probability (fun x => bad (data.residueOrigin x)) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      ∀ A : ℝ, 0 ≤ A → A ≤ Real.exp (C * Real.log L) →
      A * (data.residueLaw B hB).average (fun x =>
        freeDeletionPositiveRow D padding bad (data.residueOrigin x)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [paperFreeRareRow W C hW hC, eventually_ge_atTop (1 : ℝ)]
    with L hb hL
  intro h M B data hp hq hB bad hbad D hD padding hpadding A hA hAcap
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  let μ := data.residueLaw B hB
  let ν : FiniteLaw PUnit := ⟨fun _ => 1, by intro x; norm_num, by simp⟩
  have hproduct (f : (↥(data.P ∪ data.Q) → Fin B) → ℝ) :
      (μ.product ν).average (fun x => f x.1) = μ.average f := by
    rw [FiniteLaw.average_product]
    apply congrArg μ.average
    funext x
    exact ν.average_const (f x)
  have hprob : (μ.product ν).probability (fun x => bad (data.residueOrigin x.1)) ≤
      Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
    change (μ.product ν).average (fun x => if bad (data.residueOrigin x.1) then 1 else 0) ≤ _
    rw [hproduct (fun x => if bad (data.residueOrigin x) then 1 else 0)]
    exact hbad
  have hm := hb h M B data hp hq hB PUnit ν 0
    (fun x => bad (data.residueOrigin x.1)) hprob A hA hAcap
  simp only [add_zero] at hm
  rw [hproduct (fun x => primeRowMajorant P data.Q (data.residueOrigin x) *
    if bad (data.residueOrigin x) then 1 else 0)] at hm
  have hrow (x : ↥(data.P ∪ data.Q) → Fin B) :
      freeDeletionPositiveRow D padding bad (data.residueOrigin x) ≤
      primeRowMajorant P data.Q (data.residueOrigin x) *
        if bad (data.residueOrigin x) then 1 else 0 := by
    exact positive_rare_row_bound P (paperCenteredPrimeBands_prime _ W _)
      (paperCenteredPrimeBands_disjoint _ W _
        (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith))
      data.Q D data.primeQ hD padding hpadding (data.residueOrigin x) _
  exact (mul_le_mul_of_nonneg_left (μ.average_mono hrow) hA).trans hm

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperFreeModelRow
