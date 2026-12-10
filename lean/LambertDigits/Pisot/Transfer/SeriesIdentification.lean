import LambertDigits.Pisot.Transfer.Basis

/-! # Positive-index coefficient agreement preserves the actual series point -/

noncomputable section
namespace LambertDigits.Pisot.Transfer

theorem betaSeries_congr_positive (β : ℝ) {u v : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < n → u n = v n) :
    LambertDigits.Pisot.Geometry.betaSeries β u = LambertDigits.Pisot.Geometry.betaSeries β v := by
  rw [LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ, LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
  apply tsum_congr
  intro n
  rw [h (n + 1) (Nat.succ_pos n)]

theorem matrixSeriesPoint_congr_positive {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℤ)
    {u u' : ℕ → ℤ} (h : ∀ n : ℕ, 0 < n → u n = u' n) :
    matrixSeriesPoint A β v u = matrixSeriesPoint A β v u' := by
  unfold matrixSeriesPoint
  rw [betaSeries_congr_positive β h]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.betaSeries_congr_positive
#print axioms LambertDigits.Pisot.Transfer.matrixSeriesPoint_congr_positive
