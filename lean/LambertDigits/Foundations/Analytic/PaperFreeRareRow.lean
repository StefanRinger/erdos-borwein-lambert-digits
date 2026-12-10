import LambertDigits.Foundations.Analytic.LiteralPaperSupplyGeometry
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ActualRareRow

/-! # A free rare deletion under the literal paper product law

The rare event is arbitrary and may depend on an additional independent
finite coordinate, for example the progression residue. The original
paper prime bands, full padding weight, and exponent 9/10 are retained.
-/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the full literal row has the
required rare-event saving for any event, including events depending
on an extra independent progression coordinate.
-/
theorem paperFreeRareRow (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (α : Type) [Fintype α] (ν : FiniteLaw α) (site : ℤ)
        (bad : (↥(data.P ∪ data.Q) → Fin B) × α → Prop),
      ((data.residueLaw B hB).product ν).probability bad ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ A : ℝ, 0 ≤ A → A ≤ Real.exp (C * Real.log L) →
      A * ((data.residueLaw B hB).product ν).average (fun x =>
        primeRowMajorant (paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W
          (primeSupplyCount W L)) data.Q (data.residueOrigin x.1 + site) *
            if bad x then 1 else 0) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [eventuallyLiteralPaperColumnMasses W (by linarith),
    modFiveThetaInput.eventually_padding_pool_mass ∅,
    eventually_rare_row_decay C hC, eventually_ge_atTop (1 : ℝ)]
    with L hcolumns hpadding hdecay hL
  intro h M B data hp hq hB α _ ν site bad hbad A hA hAcap
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  let μ := data.residueLaw B hB
  let F := fun x : ↥(data.P ∪ data.Q) → Fin B =>
    primeRowMajorant P data.Q (data.residueOrigin x + site)
  have hsub (j : Fin J) : P j ⊆ data.P := by
    rw [hp]
    exact paperCenteredPrimeBand_subset_pool _ W J j
  have hdisjoint (j l : Fin J) (hne : l ≠ j) : Disjoint (P j) (P l) :=
    paperCenteredPrimeBands_disjoint _ W J
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith) j l hne
  have hV (j : Fin J) : primeHarmonicMass (P j) ≤ 2 * W := (hcolumns j).2
  have hQ : (∑ p ∈ data.Q, 1 / (p : ℝ)) ≤ Real.log L := by
    rw [hq, ← primeHarmonicMass_eq_sum]
    exact (primeHarmonicMass_mono sdiff_subset).trans hpadding
  have hJ : (J : ℝ) * (6 * W) ≤ Real.log L := by
    have hj := primeSupplyCount_mul_bound W L (by linarith) hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hj
    linarith [Real.log_nonneg hL]
  have hm : μ.average (fun x => (F x) ^ 2) ≤ L ^ (25 : ℕ) :=
    data.prime_row_second_moment_polynomial hB P hsub hdisjoint site L W hL hW hQ hV hJ
  have hmprod : (μ.product ν).average (fun x => (F x.1) ^ 2) ≤ L ^ (25 : ℕ) := by
    rw [FiniteLaw.average_product]
    simp only [ν.average_const]
    exact hm
  have hsq := ((μ.product ν).square_event_average_le (fun x => F x.1) bad).trans
    (mul_le_mul hmprod hbad ((μ.product ν).probability_nonneg bad) (by positivity))
  have hnonneg : 0 ≤ (μ.product ν).average
      (fun x => F x.1 * if bad x then 1 else 0) := by
    apply (μ.product ν).average_nonneg
    intro x
    apply mul_nonneg (primeRowMajorant_nonneg P data.Q _)
    split_ifs <;> norm_num
  exact hdecay A _ hA hnonneg hAcap hsq

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperFreeRareRow
