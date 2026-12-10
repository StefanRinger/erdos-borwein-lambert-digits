/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ActiveWindows
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeReciprocalTheorem

/-! The density parameter of an actual prime subset is at most one. -/
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface Filter Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Topology Classical
noncomputable section

/-- Paper: lem:half-distance (Lemma E.15), every active prefix is
    dominated by the full prime reciprocal prefix. -/
theorem activePrimeReciprocalSum_le_all (P₀ : Set ℕ) (y : ℝ) :
    activePrimeReciprocalSum P₀ y ≤ ∑ p ∈ sievePrimesUpTo y, (1 : ℝ) / p := by
  rw [activePrimeReciprocalSum_eq]
  have heq : (⌊y⌋₊).primesLE = sievePrimesUpTo y := by
    ext p
    simp only [Nat.mem_primesLE,sievePrimesUpTo,mem_filter,mem_Iic]
  rw [← heq]
  simp only [one_div]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Paper: lem:half-distance (Lemma E.15), the apparent upper density
    restriction follows from the stated Mertens hypothesis itself. -/
theorem mertensDensity_le_one {P₀ : Set ℕ} {κ B : ℝ}
    (hM : MertensDensity P₀ κ B) : κ ≤ 1 := by
  obtain ⟨C,hC⟩ := primeReciprocalInput
  by_contra hn
  have hk : 0 < κ-1 := by linarith
  have hlam : Tendsto lam atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ht := (hlam.const_mul_atTop hk).eventually_gt_atTop (B+C)
  obtain ⟨y,hy,hylarge⟩ := ((eventually_ge_atTop (3 : ℝ)).and ht).exists
  have ha := (abs_le.mp (hM.2 y hy)).1
  have hb := (abs_le.mp (hC y (by linarith))).2
  have hc := activePrimeReciprocalSum_le_all P₀ y
  dsimp only [lam] at hylarge
  nlinarith

#print axioms mertensDensity_le_one
end
end LambertDigits.Correlation.Construction
