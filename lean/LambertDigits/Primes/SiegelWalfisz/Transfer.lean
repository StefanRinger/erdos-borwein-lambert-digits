import LambertDigits.Primes.SiegelWalfisz.Assumptions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Tauto

/-! # Universal transfer from the horizontal Euler series to the prime block

The fresh contract gate inserts the likewise checked weight and Euler
identity theorems and closes the unchanged transfer contract.

The reusable final theorem has two explicit inputs: the real weight estimate
and the horizontal Euler identity. The existing absolutely summable
prime-power error is reused. The universal constant is the weight constant
plus `LambertDigits.PrimeInputs.primePowerConstant`.
-/

set_option autoImplicit false

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.SiegelWalfisz

/-- The horizontal weight is nonnegative at positive natural indices. -/
theorem powerWeight_nonneg {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    {n : ℕ} (hn : 1 ≤ n) : 0 ≤ powerWeight a b n := by
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hdiv : 1 / Real.log b ≤ 1 / Real.log a :=
    one_div_le_one_div_of_le hla hlab
  have hexp : (-1 : ℝ) / Real.log a ≤ -1 / Real.log b := by
    simpa only [neg_div] using neg_le_neg hdiv
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hnR hexp)

/-- The upper bound one is independent of both endpoints. -/
theorem powerWeight_le_one {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    {n : ℕ} (hn : 1 ≤ n) : powerWeight a b n ≤ 1 := by
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he : (-1 : ℝ) / Real.log b ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) hlb.le
  calc
    powerWeight a b n ≤ (n : ℝ) ^ (-1 / Real.log b) :=
      sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR he

private def primeTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then (χ (n : ZMod q) * LambertDigits.PrimeInputs.archPhase t n) / (n : ℂ) else 0

private def sharpPrimeTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t a b : ℝ) (n : ℕ) : ℂ :=
  primeTerm χ t n * ((if a < (n : ℝ) ∧ (n : ℝ) ≤ b then 1 else 0 : ℝ) : ℂ)

private theorem norm_primeTerm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ‖primeTerm χ t n‖ ≤ 1 / (n : ℝ) := by
  by_cases hp : n.Prime
  · simp only [primeTerm, if_pos hp, norm_div, norm_mul,
      LambertDigits.PrimeInputs.norm_archPhase, mul_one, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg n)
  · simp only [primeTerm, if_neg hp, norm_zero]
    positivity

private theorem norm_primeTerm_mul_weightError_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t a b : ℝ) (n : ℕ) :
    ‖primeTerm χ t n *
      (((if a < (n : ℝ) ∧ (n : ℝ) ≤ b then 1 else 0) -
        powerWeight a b n : ℝ) : ℂ)‖ ≤ primeWeightError a b n := by
  by_cases hp : n.Prime
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (1 / (n : ℝ)) *
          |(if a < (n : ℝ) ∧ (n : ℝ) ≤ b then 1 else 0) - powerWeight a b n| :=
        mul_le_mul_of_nonneg_right (norm_primeTerm_le χ t n) (abs_nonneg _)
      _ = primeWeightError a b n := by
        rw [primeWeightError, if_pos hp, abs_sub_comm]
        ring
  · simp [primeTerm, primeWeightError, hp]

private theorem norm_prime_term_sub_log_euler_coeff_mul_weight_le
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ‖(primeTerm χ t n - LambertDigits.PrimeInputs.logEulerCoeff χ t n) *
      (powerWeight a b n : ℂ)‖ ≤ LambertDigits.PrimeInputs.primePowerError n := by
  rcases n with _ | n
  · simp [primeTerm]
  have hn : 1 ≤ n + 1 := by omega
  have hw0 := powerWeight_nonneg ha hab hn
  have hw1 := powerWeight_le_one ha hab hn
  have hcoeff : ‖primeTerm χ t (n + 1) - LambertDigits.PrimeInputs.logEulerCoeff χ t (n + 1)‖ ≤
      LambertDigits.PrimeInputs.primePowerError (n + 1) := by
    rw [norm_sub_rev]
    exact LambertDigits.PrimeInputs.norm_log_euler_coeff_sub_prime_le χ t (n + 1)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  calc
    _ ≤ LambertDigits.PrimeInputs.primePowerError (n + 1) * powerWeight a b (n + 1) :=
      mul_le_mul_of_nonneg_right hcoeff hw0
    _ ≤ LambertDigits.PrimeInputs.primePowerError (n + 1) * 1 :=
      mul_le_mul_of_nonneg_left hw1 (LambertDigits.PrimeInputs.prime_power_error_nonneg (n + 1))
    _ = _ := mul_one _

private theorem norm_sharpPrimeTerm_sub_powerEulerTerm_le
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ‖sharpPrimeTerm χ t a b n - powerEulerTerm χ t a b n‖ ≤
      primeWeightError a b n + LambertDigits.PrimeInputs.primePowerError n := by
  have heq : sharpPrimeTerm χ t a b n - powerEulerTerm χ t a b n =
      primeTerm χ t n *
        (((if a < (n : ℝ) ∧ (n : ℝ) ≤ b then 1 else 0) -
          powerWeight a b n : ℝ) : ℂ) +
        (primeTerm χ t n - LambertDigits.PrimeInputs.logEulerCoeff χ t n) *
          (powerWeight a b n : ℂ) := by
    simp only [sharpPrimeTerm, powerEulerTerm, Complex.ofReal_sub]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_primeTerm_mul_weightError_le χ t a b n)
    (norm_prime_term_sub_log_euler_coeff_mul_weight_le χ t ha hab n))

private theorem summable_sharpPrimeTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t a : ℝ) {b : ℝ} (hb : 0 ≤ b) : Summable (sharpPrimeTerm χ t a b) := by
  apply summable_of_ne_finset_zero (s := range (⌊b⌋₊ + 1))
  intro n hn
  have hnb : ¬(n : ℝ) ≤ b := by
    intro hle
    exact hn (mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_floor_iff hb).mpr hle)))
  simp [sharpPrimeTerm, hnb]

private theorem tsum_sharpPrimeTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (∑' n : ℕ, sharpPrimeTerm χ t a b n) = LambertDigits.PrimeInputs.primeBlockSum χ t a b := by
  let P := (range (⌊b⌋₊ + 1)).filter (fun n : ℕ => a < (n : ℝ))
  have hmem (n : ℕ) : n ∈ P ↔ a < (n : ℝ) ∧ (n : ℝ) ≤ b := by
    simp only [P, mem_filter, mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hb, and_comm]
  have hzero (n : ℕ) (hn : n ∉ P) : sharpPrimeTerm χ t a b n = 0 := by
    have hn' : ¬(a < (n : ℝ) ∧ (n : ℝ) ≤ b) := by
      simpa only [← hmem n] using hn
    simp [sharpPrimeTerm, hn']
  rw [tsum_eq_sum (s := P) hzero]
  calc
    _ = ∑ n ∈ P, primeTerm χ t n := by
      apply sum_congr rfl
      intro n hn
      simp [sharpPrimeTerm, (hmem n).mp hn]
    _ = LambertDigits.PrimeInputs.primeBlockSum χ t a b := by
      change (∑ n ∈ (range (⌊b⌋₊ + 1)).filter (fun n : ℕ => a < (n : ℝ)),
        if n.Prime then
          (χ (n : ZMod q) * LambertDigits.PrimeInputs.archPhase t n) / (n : ℂ) else 0) = _
      rw [LambertDigits.PrimeInputs.primeBlockSum, Nat.primesLE_eq_filter_range, ← sum_filter]
      congr 1
      ext n
      simp only [mem_filter]
      tauto

/-- The real weight error and exact Euler identity give the universal
transfer with no further analytic input. -/
theorem powers_block_transfer (hGewicht : primePowersWeightError)
    (hEuler : horizontalEulerIdentity) : powersBlockTransfer := by
  rcases hGewicht with ⟨C, hC, hGewicht⟩
  refine ⟨C + LambertDigits.PrimeInputs.primePowerConstant,
    add_pos_of_pos_of_nonneg hC LambertDigits.PrimeInputs.prime_power_constant_nonneg, ?_⟩
  intro q _hq χ t a b ha hab
  have hb : 0 ≤ b := by linarith
  rcases hGewicht a b ha hab with ⟨hW, hWC⟩
  rcases hEuler q χ t a b ha hab with ⟨hE, hEI⟩
  have hP := summable_sharpPrimeTerm χ t a hb
  have hmajor := hW.add LambertDigits.PrimeInputs.summable_prime_power_error
  have hnorm : Summable (fun n : ℕ =>
      ‖sharpPrimeTerm χ t a b n - powerEulerTerm χ t a b n‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_sharpPrimeTerm_sub_powerEulerTerm_le χ t ha hab)
  calc
    ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b - horizontalLogIntegral χ t a b‖ =
        ‖∑' n : ℕ, (sharpPrimeTerm χ t a b n - powerEulerTerm χ t a b n)‖ := by
      simp only [hP.tsum_sub hE, tsum_sharpPrimeTerm χ t a hb, hEI,
        powerEulerBlock]
    _ ≤ ∑' n : ℕ, ‖sharpPrimeTerm χ t a b n - powerEulerTerm χ t a b n‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (primeWeightError a b n + LambertDigits.PrimeInputs.primePowerError n) :=
      hnorm.tsum_le_tsum (norm_sharpPrimeTerm_sub_powerEulerTerm_le χ t ha hab) hmajor
    _ = (∑' n : ℕ, primeWeightError a b n) + LambertDigits.PrimeInputs.primePowerConstant := by
      simpa only [LambertDigits.PrimeInputs.primePowerConstant] using
        hW.tsum_add LambertDigits.PrimeInputs.summable_prime_power_error
    _ ≤ C + LambertDigits.PrimeInputs.primePowerConstant := add_le_add hWC le_rfl

#print axioms powerWeight_nonneg
#print axioms powerWeight_le_one
#print axioms powers_block_transfer

end LambertDigits.Primes.SiegelWalfisz
