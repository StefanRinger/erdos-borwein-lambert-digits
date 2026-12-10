import LambertDigits.Pairs.FixedGap.Definitions

/-! # Exact cancellation of the number of fixed residue classes -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), summing any chosen
classes cancels their R/u normalization exactly; no extra R factor occurs. -/
theorem sumWeightedClassErrors {R : ℕ} (hR : 0 < R)
    (S : Finset (Fin R)) (x y : Fin R → ℝ) (p E : ℝ) (hE : 0 ≤ E)
    (hclass : ∀ r ∈ S, |(R : ℝ)*x r-p*y r| ≤ E) :
    |(∑ r ∈ S, x r) - p/R * (∑ r ∈ S, y r)| ≤ E := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have he : (∑ r ∈ S, x r) - p/R * (∑ r ∈ S, y r) =
      (∑ r ∈ S, ((R : ℝ)*x r-p*y r))/R := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    field_simp
    <;> ring
  have hcard : (S.card : ℝ) ≤ R := by
    exact_mod_cast (show S.card ≤ R by
      simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ S))
  rw [he, abs_div, abs_of_pos hRr]
  calc
    _ ≤ (∑ r ∈ S, |(R : ℝ)*x r-p*y r|)/R :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hRr.le
    _ ≤ (∑ _r ∈ S, E)/R :=
      div_le_div_of_nonneg_right (sum_le_sum hclass) hRr.le
    _ = (S.card : ℝ)*E/R := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ)*E/R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hE) hRr.le
    _ = E := by field_simp

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.sumWeightedClassErrors
