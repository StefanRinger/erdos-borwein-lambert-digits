import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The canonical Euler-product logarithm

For contour shifting, the coarser right-half-plane bound
`‖log L(s,χ)‖ ≤ 1 + 1/(Re s-1)` suffices. It follows directly from
`Λ(n)/log n ≤ 1` and the integral test; the sharper logarithmic zeta
bound used in the manuscript is not assumed as extra number theory here.
-/

noncomputable section
open Complex Set MeasureTheory

namespace LambertDigits.PrimeInputs

def eulerLogCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * ArithmeticFunction.vonMangoldt n / Real.log n

def eulerLog {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LSeries (eulerLogCoeff χ) s

theorem norm_euler_log_coeff_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖eulerLogCoeff χ n‖ ≤ 1 := by
  by_cases hn0 : n = 0
  · simp [eulerLogCoeff, hn0]
  by_cases hn1 : n = 1
  · simp [eulerLogCoeff, hn1]
  have hn : 1 < n := by omega
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [eulerLogCoeff, norm_div, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Real.norm_of_nonneg hlog.le]
  calc
    ‖χ n‖ * ArithmeticFunction.vonMangoldt n / Real.log n ≤
        1 * ArithmeticFunction.vonMangoldt n / Real.log n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (χ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg)
        hlog.le
    _ ≤ 1 := by
      rw [one_mul, div_le_one hlog]
      exact ArithmeticFunction.vonMangoldt_le_log

theorem eulerLog_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (eulerLogCoeff χ) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_euler_log_coeff_le_one χ n) hs

theorem eulerLog_differentiableOn {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (eulerLog χ) {s : ℂ | 1 < s.re} := by
  have ha : LSeries.abscissaOfAbsConv (eulerLogCoeff χ) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_euler_log_coeff_le_one χ n⟩
  apply (LSeries_differentiableOn (eulerLogCoeff χ)).mono
  intro s hs
  exact ha.trans_lt (by exact_mod_cast hs)

theorem exp_eulerLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : Complex.exp (eulerLog χ s) = χ.LFunction s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_eq_exp_LSeries hs

/-- The elementary integral test with an explicit absolute coefficient. -/
theorem tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := by linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr hexp
  have hsum' : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    hsum.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Ici 1) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -σ ≤ 0)).mono
      (by intro x hx; change (1 : ℝ) ≤ x at hx; change (0 : ℝ) < x; linarith)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-σ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-σ))
    1 (by simpa using hanti) (by simpa using hint)
    (by intro x hx; have hx1 : (1 : ℝ) < x := by simpa using hx
        exact Real.rpow_nonneg (by linarith : 0 ≤ x) (-σ))
  norm_num only [Nat.cast_one] at htail
  rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow] at htail
  have hden : -(1 : ℝ) / (-σ + 1) = 1 / (σ - 1) := by
    rw [show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq]
  rw [hden] at htail
  rw [hsum.tsum_eq_zero_add, hsum'.tsum_eq_zero_add]
  have hσ0 : -σ ≠ 0 := by linarith
  simpa only [Nat.cast_zero, Real.zero_rpow hσ0, zero_add, Nat.cast_one,
    Real.one_rpow] using add_le_add (le_refl (1 : ℝ)) htail

/-- Uniformity in the modulus, character and imaginary part. -/
theorem norm_eulerLog_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖eulerLog χ s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum := eulerLog_summable χ hs
  have hmajor : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hterm : ∀ n : ℕ, ‖LSeries.term (eulerLogCoeff χ) s n‖ ≤ (n : ℝ) ^ (-s.re) := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn, Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
      exact div_le_div_of_nonneg_right (norm_euler_log_coeff_le_one χ n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hterm hmajor).trans (tsum_nat_rpow_neg_le hs))

#print axioms exp_eulerLog
#print axioms norm_eulerLog_le

end LambertDigits.PrimeInputs
