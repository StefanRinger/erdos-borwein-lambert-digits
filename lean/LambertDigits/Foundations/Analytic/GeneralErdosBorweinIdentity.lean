import LambertDigits.Foundations.Analytic.GeneralQLogarithm

noncomputable section
open scoped BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Applications.Classical LambertDigits.Applications.Extensions

/-- Paper: qlog:identities, the exact EB difference
for every real |q| > 1, with no restriction to signed integer bases.
-/
theorem generalErdosBorweinDifference {q : ℝ} (hq : 1 < |q|) :
    signedErdosBorwein q - qLogTwo q = 2 * signedErdosBorwein (q ^ 2) := by
  have hq2 : 1 < |q ^ 2| := by
    simpa only [abs_pow] using one_lt_pow₀ hq (by decide : (2 : ℕ) ≠ 0)
  have hterm (n : ℕ+) :
      1 / (q ^ (n : ℕ) - 1) = 1 / (q ^ (n : ℕ) + 1) +
        2 * (1 / ((q ^ 2) ^ (n : ℕ) - 1)) := by
    have hpow : 1 < |q ^ (n : ℕ)| := by
      simpa only [abs_pow] using one_lt_pow₀ hq (Nat.ne_of_gt n.pos)
    have hm : q ^ (n : ℕ) - 1 ≠ 0 := by
      intro hz
      have he : q ^ (n : ℕ) = 1 := by linarith
      simpa [he] using hpow
    have hp : q ^ (n : ℕ) + 1 ≠ 0 := by
      intro hz
      have he : q ^ (n : ℕ) = -1 := by linarith
      simpa [he] using hpow
    have hsq : (q ^ 2) ^ (n : ℕ) = (q ^ (n : ℕ)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hsq]
    have hs : (q ^ (n : ℕ)) ^ 2 - 1 ≠ 0 := by
      rw [show (q ^ (n : ℕ)) ^ 2 - 1 =
        (q ^ (n : ℕ) - 1) * (q ^ (n : ℕ) + 1) by ring]
      exact mul_ne_zero hm hp
    field_simp
    <;> ring
  have hsplus := summable_plusLambertValueAt_terms hq
  have hssquare := (signedErdosBorweinSummable hq2).mul_left (2 : ℝ)
  have heq : signedErdosBorwein q = plusLambertValueAt q +
      2 * signedErdosBorwein (q ^ 2) := by
    unfold signedErdosBorwein
    simp_rw [hterm]
    rw [hsplus.tsum_add hssquare, tsum_mul_left]
    rfl
  rw [qLogTwo_eq_plusLambertValueAt_of_one_lt_abs hq, heq]
  ring

/-- Paper: qlog:identities, both literal identities
at two, for every admissible real q.
-/
theorem generalQLogarithmTwoIdentities {q : ℝ} (hq : 1 < |q|) :
    qLogarithm q 2 = (∑' n : ℕ+, 1 / (q ^ (n : ℕ) + 1)) ∧
    qLogarithm q 2 = signedErdosBorwein q - 2 * signedErdosBorwein (q ^ 2) := by
  rw [qLogarithmTwo]
  constructor
  · exact qLogTwo_eq_plusLambertValueAt_of_one_lt_abs hq
  · have h := generalErdosBorweinDifference hq
    linarith

end LambertDigits.Foundations.Analytic
