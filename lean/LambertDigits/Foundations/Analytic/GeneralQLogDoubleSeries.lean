import LambertDigits.Applications.Extensions.LambertShiftIdentities

noncomputable section
open scoped BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Applications.Classical

/-- Paper: qlog:identities, the actual geometric double
series for an arbitrary real expansion parameter.
-/
def generalQLogDoubleTerm (q z : ℝ) (n k : ℕ) : ℝ :=
  z ^ (n + 1) * qLogDoubleTerm q n k

/-- Paper: qlog:identities, absolute convergence of the
original double series for every |z| < |q|, with either sign of q.
-/
theorem generalQLogDoubleSummable {q z : ℝ} (hq : 1 < |q|) (hz : |z| < |q|) :
    Summable (Function.uncurry (generalQLogDoubleTerm q z)) := by
  have hqpos : 0 < |q| := by linarith
  have hR0 : 0 ≤ |q|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hR1 : |q|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hA0 : 0 ≤ |z| * |q|⁻¹ := mul_nonneg (abs_nonneg _) hR0
  have hA1 : |z| * |q|⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one hqpos).mpr hz
  have hga := (summable_geometric_of_lt_one hA0 hA1).comp_injective
    (fun a b (h : a + 1 = b + 1) => by omega)
  have hgr := summable_geometric_of_lt_one hR0 hR1
  have hp := hga.mul_of_nonneg hgr (fun n => pow_nonneg hA0 (n + 1))
    (fun k => pow_nonneg hR0 k)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hp
  rintro ⟨n, k⟩
  change ‖generalQLogDoubleTerm q z n k‖ ≤ _
  rw [generalQLogDoubleTerm, norm_mul, norm_pow, qLogDoubleTerm_norm, Real.norm_eq_abs]
  calc
    |z| ^ (n + 1) * (|q|⁻¹) ^ ((n + 1) * (k + 1)) =
        (|z| * |q|⁻¹) ^ (n + 1) * (|q|⁻¹) ^ ((n + 1) * k) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, mul_pow]
      ring
    _ ≤ (|z| * |q|⁻¹) ^ (n + 1) * (|q|⁻¹) ^ k := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA0 _)
      apply pow_le_pow_of_le_one hR0 hR1.le
      nlinarith [Nat.zero_le (n * k)]

/-- Paper: qlog:identities, the exact row sum, before
any exchange of infinite sums.
-/
theorem generalQLogDoubleRow {q : ℝ} (hq : 1 < |q|) (z : ℝ) (n : ℕ) :
    (∑' k : ℕ, generalQLogDoubleTerm q z n k) =
      (-1 : ℝ) ^ n * z ^ (n + 1) / (q ^ (n + 1) - 1) := by
  simp only [generalQLogDoubleTerm, tsum_mul_left, qLogDoubleTerm_row_sum hq]
  ring

end LambertDigits.Foundations.Analytic
