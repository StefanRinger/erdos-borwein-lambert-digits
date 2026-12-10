import LambertDigits.Foundations.Analytic.GeneralQLogDoubleSeries

noncomputable section
open scoped BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Applications.Classical LambertDigits.Applications.Extensions

/-- Paper: qlog:identities, the exact column sum for
every real parameter inside the original convergence disk.
-/
theorem generalQLogDoubleColumn {q z : ℝ} (hq : 1 < |q|) (hz : |z| < |q|)
    (k : ℕ) :
    (∑' n : ℕ, generalQLogDoubleTerm q z n k) = z / (q ^ (k + 1) + z) := by
  let v : ℝ := q ^ (k + 1)
  let a : ℝ := z / v
  have hvabs : |z| < |v| := by
    apply hz.trans_le
    simpa only [v, abs_pow] using le_self_pow₀ hq.le (Nat.succ_ne_zero k)
  have hvpos : 0 < |v| := lt_of_le_of_lt (abs_nonneg _) hvabs
  have hv : v ≠ 0 := abs_pos.mp hvpos
  have hi : ‖-a‖ < 1 := by
    rw [norm_neg]
    dsimp [a]
    rw [abs_div]
    exact (div_lt_one hvpos).mpr hvabs
  have hden : 1 + a ≠ 0 := by
    intro h
    have ha : a = -1 := by linarith
    norm_num [ha] at hi
  have hvz : v + z ≠ 0 := by
    intro h
    have hzv : z = -v := by linarith
    simpa [hzv] using hvabs
  have hterm (n : ℕ) : generalQLogDoubleTerm q z n k = a * (-a) ^ n := by
    calc
      _ = (-1 : ℝ) ^ n * (z / v) ^ (n + 1) := by
        dsimp [generalQLogDoubleTerm, qLogDoubleTerm, v]
        rw [Nat.mul_comm (n + 1) (k + 1), pow_mul, div_pow]
        ring
      _ = _ := by
        dsimp [a]
        rw [neg_pow, pow_succ]
        ring
  calc
    _ = a * (1 - (-a))⁻¹ := by
      simp_rw [hterm]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hi]
    _ = z / (v + z) := by
      simp only [sub_neg_eq_add]
      dsimp [a] at hden ⊢
      field_simp
      <;> ring

/-- Paper: qlog:identities, absolute convergence of the
original q-logarithm coefficients for arbitrary |z| < |q|.
-/
theorem generalQLogarithmSummable {q z : ℝ} (hq : 1 < |q|) (hz : |z| < |q|) :
    Summable (fun n : ℕ+ => (-1 : ℝ) ^ ((n : ℕ) - 1) * z ^ (n : ℕ) /
      (q ^ (n : ℕ) - 1)) := by
  rw [summable_pnat_iff_summable_succ
    (f := fun n : ℕ => (-1 : ℝ) ^ (n - 1) * z ^ n / (q ^ n - 1))]
  have h := (generalQLogDoubleSummable hq hz).prod
  simp only [Function.uncurry_apply_pair, generalQLogDoubleRow hq] at h
  simpa only [Nat.add_sub_cancel] using h

/-- Paper: qlog:identities, absolute convergence of the
actual Lambert series for arbitrary |z| < |q|.
-/
theorem generalPlusLambertSummable {q z : ℝ} (hq : 1 < |q|) (hz : |z| < |q|) :
    Summable (fun n : ℕ+ => z / (q ^ (n : ℕ) + z)) := by
  rw [summable_pnat_iff_summable_succ (f := fun n : ℕ => z / (q ^ n + z))]
  have h := (generalQLogDoubleSummable hq hz).prod_symm.prod
  simpa only [Function.uncurry_apply_pair, Prod.swap_prod_mk,
    generalQLogDoubleColumn hq hz] using h

/-- Paper: qlog:identities, the full literal first
identity for every real q with |q| > 1 and every real |z| < |q|.
-/
theorem generalQLogarithmIdentity {q z : ℝ} (hq : 1 < |q|) (hz : |z| < |q|) :
    qLogarithm q (1 + z) = ∑' n : ℕ+, z / (q ^ (n : ℕ) + z) := by
  unfold qLogarithm
  have hzarg : 1 + z - 1 = z := by ring
  simp only [hzarg]
  rw [tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => (-1 : ℝ) ^ (n - 1) * z ^ n / (q ^ n - 1)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => z / (q ^ n + z))]
  simp only [Nat.add_sub_cancel]
  calc
    _ = ∑' n : ℕ, ∑' k : ℕ, generalQLogDoubleTerm q z n k := by
      exact tsum_congr fun n => (generalQLogDoubleRow hq z n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, generalQLogDoubleTerm q z n k :=
      (generalQLogDoubleSummable hq hz).tsum_comm.symm
    _ = _ := tsum_congr fun k => generalQLogDoubleColumn hq hz k

end LambertDigits.Foundations.Analytic
