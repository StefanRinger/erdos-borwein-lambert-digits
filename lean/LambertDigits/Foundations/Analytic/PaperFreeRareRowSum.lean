import LambertDigits.Foundations.Analytic.PaperFreeRareRow
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.RareRowSum

/-! Sum the actual free rare deletion over the complete finite bin family. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the rare-site part retains the
sum over all bins and permits an independent progression coordinate.
-/
theorem paperFreeRareRowSum (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (α : Type) [Fintype α] (ν : FiniteLaw α) (site : ℤ) (bins : Finset ℤ),
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      ∀ (bad : ℤ → ((↥(data.P ∪ data.Q) → Fin B) × α) → Prop),
      (∀ j ∈ bins, ((data.residueLaw B hB).product ν).probability (bad j) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      (∑ j ∈ bins, ((data.residueLaw B hB).product ν).average (fun x =>
        primeRowMajorant (paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L))
          data.Q (data.residueOrigin x.1 + site) * if bad j x then 1 else 0)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [paperFreeRareRow W C hW hC] with L hb
  intro h M B data hp hq hB α _ ν site bins hbins bad hbad
  by_cases hempty : bins = ∅
  · subst bins
    simp only [sum_empty]
    exact (Real.exp_pos _).le
  have hcard : 0 < (bins.card : ℝ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
  have hs : (bins.card : ℝ) *
      (∑ j ∈ bins, ((data.residueLaw B hB).product ν).average (fun x =>
        primeRowMajorant (paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L))
          data.Q (data.residueOrigin x.1 + site) * if bad j x then 1 else 0)) ≤
      (bins.card : ℝ) * Real.exp (-L ^ (9 / 10 : ℝ)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ bins, Real.exp (-L ^ (9 / 10 : ℝ)) := by
        apply sum_le_sum
        intro j hj
        exact hb h M B data hp hq hB α ν site (bad j) (hbad j hj) bins.card hcard.le hbins
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hs hcard

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperFreeRareRowSum
