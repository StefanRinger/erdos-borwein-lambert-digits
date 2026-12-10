import LambertDigits.PrimeInputs.PrimeFoundations
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# A uniformly bounded contribution from higher prime powers

The logarithmic Euler series has coefficient Λ(n)/(n log n).
Outside the primes its absolute sum is finite. We use Mathlib's
stronger theorem on the sum Λ(n)/n over nonprimes, specialized to
the single residue class modulo 1.

Every constant in this module is independent of the character, modulus,
imaginary part and both block boundaries. There is no further assumption.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

/-- The logarithmic Euler-series coefficient on Re(s)=1.
Totalized division sets its values at 0 and 1 to zero. -/
def logEulerCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
    ((χ (n : ZMod q) * archPhase t n) / (n : ℂ))

@[simp] theorem log_euler_coeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    logEulerCoeff χ t 0 = 0 := by
  simp [logEulerCoeff]

@[simp] theorem log_euler_coeff_one {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    logEulerCoeff χ t 1 = 0 := by
  simp [logEulerCoeff]

/-- The coefficients are majorized by the harmonic coefficient. -/
theorem norm_log_euler_coeff_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ‖logEulerCoeff χ t n‖ ≤ 1 / (n : ℝ) := by
  rcases n with _ | _ | n
  · simp
  · simp
  change ‖logEulerCoeff χ t (n + 2)‖ ≤ 1 / ((n + 2 : ℕ) : ℝ)
  have hlog : 0 < Real.log (n + 2 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n + 2 by omega))
  have hratio : ArithmeticFunction.vonMangoldt (n + 2) /
      Real.log (n + 2 : ℕ) ≤ 1 :=
    (div_le_one hlog).mpr ArithmeticFunction.vonMangoldt_le_log
  have hratio0 : 0 ≤ ArithmeticFunction.vonMangoldt (n + 2) /
      Real.log (n + 2 : ℕ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le
  simp only [logEulerCoeff, norm_mul, norm_div, norm_archPhase, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    abs_of_nonneg hlog.le, Complex.norm_natCast]
  calc
    _ ≤ 1 * (1 / ((n + 2 : ℕ) : ℝ)) := mul_le_mul hratio
      (div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg _))
      (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) zero_le_one
    _ = _ := one_mul _

/-- At primes the Euler coefficient is exactly the reciprocal-prime summand. -/
theorem log_euler_coeff_prime {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {p : ℕ} (hp : p.Prime) :
    logEulerCoeff χ t p = (χ (p : ZMod q) * archPhase t p) / (p : ℂ) := by
  have hlog : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  simp [logEulerCoeff, ArithmeticFunction.vonMangoldt_apply_prime hp, hlog]

/-- The nonnegative absolute coefficient mass of higher prime powers. -/
def primePowerError (n : ℕ) : ℝ :=
  (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) /
    ((n : ℝ) * Real.log (n : ℝ))

@[simp] theorem prime_power_error_zero : primePowerError 0 = 0 := by
  simp [primePowerError]

@[simp] theorem prime_power_error_one : primePowerError 1 = 0 := by
  simp [primePowerError]

theorem prime_power_error_nonneg (n : ℕ) : 0 ≤ primePowerError n := by
  unfold primePowerError
  apply div_nonneg
  · split_ifs <;> positivity
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)

/-- A special case of the prime-power theorem already established in Mathlib. -/
theorem summable_nonprime_mangoldt_div :
    Summable (fun n : ℕ => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) /
      (n : ℝ)) := by
  have hs := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (0 : ZMod 1)
  apply hs.congr
  intro n
  have hn : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ArithmeticFunction.vonMangoldt.residueClass, hn]

/-- An absolutely summable error without a character or height parameter. -/
theorem summable_prime_power_error : Summable primePowerError := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := summable_nonprime_mangoldt_div.div_const (Real.log 2)
  apply hs.of_nonneg_of_le prime_power_error_nonneg
  intro n
  rcases n with _ | _ | n
  · simp
  · simp
  have hn : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
  have hlog : Real.log 2 ≤ Real.log (n + 2 : ℕ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n + 2 by omega))
  rw [primePowerError, ← div_div]
  exact div_le_div_of_nonneg_left
    (div_nonneg (by split_ifs <;> positivity) hn.le) hlog2 hlog

/-- A fixed absolute constant for all higher prime powers. -/
def primePowerConstant : ℝ := ∑' n : ℕ, primePowerError n

theorem prime_power_constant_nonneg : 0 ≤ primePowerConstant :=
  tsum_nonneg prime_power_error_nonneg

/-- The pointwise error majorant when removing higher prime powers. -/
theorem norm_log_euler_coeff_sub_prime_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖logEulerCoeff χ t n -
      (if n.Prime then (χ (n : ZMod q) * archPhase t n) / (n : ℂ) else 0)‖ ≤
        primePowerError n := by
  by_cases hp : n.Prime
  · simp [hp, log_euler_coeff_prime χ t hp, primePowerError]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hv := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  simp only [hp, if_false, sub_zero, logEulerCoeff, primePowerError,
    norm_mul, norm_div, norm_archPhase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hv, abs_of_nonneg hlog, Complex.norm_natCast]
  calc
    _ ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg _))
        (div_nonneg hv hlog)
    _ = ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by ring

/-- On every finite index set, the error is bounded by the same constant. -/
theorem norm_sum_log_euler_coeff_sub_prime_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) (P : Finset ℕ) :
    ‖(∑ n ∈ P, logEulerCoeff χ t n) -
      ∑ n ∈ P, if n.Prime then
        (χ (n : ZMod q) * archPhase t n) / (n : ℂ) else 0‖ ≤ primePowerConstant := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n _ => norm_log_euler_coeff_sub_prime_le χ t n)).trans
  exact summable_prime_power_error.sum_le_tsum P (fun n _ => prime_power_error_nonneg n)

/-- A finite open/closed block of the logarithmic Euler series. -/
def logEulerBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (t a b : ℝ) : ℂ :=
  ∑ n ∈ (range (⌊b⌋₊ + 1)).filter (fun n : ℕ => a < (n : ℝ)), logEulerCoeff χ t n

/-- The exact transition from the Euler block to the prime block with an absolute error. -/
theorem norm_log_euler_block_sub_prime_block_sum_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t a b : ℝ) :
    ‖logEulerBlock χ t a b - primeBlockSum χ t a b‖ ≤ primePowerConstant := by
  have hprime : (∑ n ∈ (range (⌊b⌋₊ + 1)).filter (fun n : ℕ => a < (n : ℝ)),
      if n.Prime then (χ (n : ZMod q) * archPhase t n) / (n : ℂ) else 0) =
      primeBlockSum χ t a b := by
    rw [primeBlockSum, Nat.primesLE_eq_filter_range, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter]
    tauto
  simpa only [logEulerBlock, hprime] using
    norm_sum_log_euler_coeff_sub_prime_le χ t
      ((range (⌊b⌋₊ + 1)).filter (fun n : ℕ => a < (n : ℝ)))

#print axioms norm_log_euler_coeff_le
#print axioms summable_prime_power_error
#print axioms norm_log_euler_block_sub_prime_block_sum_le

end LambertDigits.PrimeInputs
