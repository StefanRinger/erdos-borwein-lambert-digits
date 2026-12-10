import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Arithmetic.Model.ParameterBounds
import Mathlib.Data.Nat.GCD.BigOperators

/-! # The arithmetic side conditions of Lemma

The model lemma itself remains a named input. The modulus size,
log-log bound and allowed prime subset for its concrete application
are established here. Candidate conditions are separate.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model.PaperParameter

theorem eventually_Q_le_N_rpow (a : ℝ) (ha : 0 < a) :
    ∀ᶠ Y : ℝ in atTop, (Q Y : ℝ) ≤ (N Y) ^ a := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 13).comp lambda_tendsto).eventually_ge_atTop
      (86 / a)] with Y hlam hnu hY he
  have hlam0 : 0 < lambda Y := by linarith
  have hpow : (86 / a) * lambda Y ^ 13 ≤ Real.exp (lambda Y) :=
    (le_div_iff₀ (pow_pos hlam0 13)).mp he
  have heq : Real.exp (lambda Y) = Real.log Y := Real.exp_log (Real.log_pos hY)
  rw [heq] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow ha.le
  have hbound : 86 * lambda Y ^ 13 ≤ a * Real.log Y := by
    calc
      86 * lambda Y ^ 13 = a * ((86 / a) * lambda Y ^ 13) := by field_simp
      _ ≤ a * Real.log Y := hmul
  have hlogN : Real.log Y ≤ Real.log (N Y) :=
    Real.log_le_log (by linarith) (Y_le_N (by linarith))
  have hlogQ : Real.log (Q Y : ℝ) ≤ Real.log (N Y) * a := by
    calc
      Real.log (Q Y : ℝ) ≤ 86 * lambda Y ^ 13 := log_Q_le hlam hnu
      _ ≤ a * Real.log Y := hbound
      _ ≤ a * Real.log (N Y) := mul_le_mul_of_nonneg_left hlogN ha.le
      _ = Real.log (N Y) * a := mul_comm _ _
  rw [Real.rpow_def_of_pos (N_pos (by linarith))]
  simpa only [Real.exp_log (by exact_mod_cast Q_pos Y : (0 : ℝ) < Q Y)] using
    Real.exp_le_exp.mpr hlogQ

theorem q_le_n_eighth_threshold :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      (Q Y : ℝ) ≤ (N Y) ^ (1 / 8 : ℝ) := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp
    (eventually_Q_le_N_rpow (1 / 8) (by norm_num))
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

theorem eventually_lambda_le_two_log_log_N :
    ∀ᶠ Y : ℝ in atTop, lambda Y ≤ 2 * Real.log (Real.log (N Y)) := by
  filter_upwards [eventually_log_log_N_bounds, lambda_tendsto.eventually_ge_atTop 0]
    with Y hN hlam
  linarith [hN.1]

theorem window_upper_eq_mean_upper_bound {Y : ℝ} (hY : 0 < Y) :
    windowUpper Y = meanUpperBound Y := by
  unfold windowUpper meanUpperBound
  rw [Real.rpow_def_of_pos (N_pos hY)]
  congr 1

theorem mean_primes_coprime_q {Y : ℝ} {p : ℕ}
    (hp : p ∈ meanPrimes Y) : p.Coprime (Q Y) := by
  have hpprime : p.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hPp : P Y < p := (mem_filter.mp hp).2
  unfold Q
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply Nat.Coprime.pow_right
  apply (Nat.coprime_primes hpprime (Nat.prime_of_mem_primesLE hq)).mpr
  intro heq
  have hqP := Nat.le_of_mem_primesLE hq
  omega

theorem mean_primes_in_model_window {Y : ℝ} (hY : 0 < Y) {p : ℕ}
    (hp : p ∈ meanPrimes Y) :
    p.Prime ∧ lambda Y ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ (N Y) ^ ((lambda Y ^ 4)⁻¹) ∧ p.Coprime (Q Y) := by
  have hmem := mem_filter.mp hp
  refine ⟨Nat.prime_of_mem_primesLE hmem.1, ?_, ?_, mean_primes_coprime_q hp⟩
  · exact (Nat.le_ceil (lambda Y ^ 12)).trans_lt (by exact_mod_cast hmem.2)
  · have hpFloor : p ≤ ⌊windowUpper Y⌋₊ := Nat.le_of_mem_primesLE hmem.1
    have hpBound : (p : ℝ) ≤ windowUpper Y :=
      (by exact_mod_cast hpFloor : (p : ℝ) ≤ (⌊windowUpper Y⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.exp_pos _).le)
    simpa only [window_upper_eq_mean_upper_bound hY, meanUpperBound] using hpBound

theorem coupling_error_tendsto :
    Tendsto (fun Y => 4 / lambda Y ^ 4) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp lambda_tendsto)).const_mul 4
  simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using h

theorem coupling_error_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → 4 / lambda Y ^ 4 ≤ ε := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp
    (coupling_error_tendsto.eventually (ge_mem_nhds hε))
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

theorem candidates_distance_le (Y : ℝ) {t u : ℕ}
    (ht : t ∈ candidates Y) (hu : u ∈ candidates Y) :
    |(t : ℝ) - u| ≤ (D Y : ℝ) * (LPrime Y + 1) := by
  have htN : t ≤ D Y * (LPrime Y + 1) := by
    have h := mem_range.mp ht
    omega
  have huN : u ≤ D Y * (LPrime Y + 1) := by
    have h := mem_range.mp hu
    omega
  have htR : (t : ℝ) ≤ (D Y : ℝ) * (LPrime Y + 1) := by exact_mod_cast htN
  have huR : (u : ℝ) ≤ (D Y : ℝ) * (LPrime Y + 1) := by exact_mod_cast huN
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- All finite side conditions of the actual Lemma application hold
simultaneously for every real scale beyond one threshold.
-/
theorem lemma26_parameter_threshold :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      1 < lambda Y ∧ 0 < Q Y ∧ (Q Y : ℝ) ≤ (N Y) ^ (1 / 8 : ℝ) ∧
      lambda Y ≤ 2 * Real.log (Real.log (N Y)) ∧
      ((candidates Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      (∀ t ∈ candidates Y, ∀ u ∈ candidates Y, |(t : ℝ) - u| < lambda Y ^ 12) ∧
      (∀ p ∈ meanPrimes Y, p.Prime ∧ lambda Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ (N Y) ^ ((lambda Y ^ 4)⁻¹) ∧ p.Coprime (Q Y)) := by
  have hready : ∀ᶠ Y : ℝ in atTop,
      1 < lambda Y ∧ 0 < Q Y ∧ (Q Y : ℝ) ≤ (N Y) ^ (1 / 8 : ℝ) ∧
      lambda Y ≤ 2 * Real.log (Real.log (N Y)) ∧
      ((candidates Y).card : ℝ) ≤ lambda Y ^ 3 ∧
      (∀ t ∈ candidates Y, ∀ u ∈ candidates Y, |(t : ℝ) - u| < lambda Y ^ 12) ∧
      (∀ p ∈ meanPrimes Y, p.Prime ∧ lambda Y ^ 12 < (p : ℝ) ∧
        (p : ℝ) ≤ (N Y) ^ ((lambda Y ^ 4)⁻¹) ∧ p.Coprime (Q Y)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), lambda_tendsto.eventually_gt_atTop 1,
      eventually_Q_le_N_rpow (1 / 8) (by norm_num),
      eventually_lambda_le_two_log_log_N, eventually_candidates_bounds,
      eventually_candidates_diameter] with Y hY hlam hQ hlog hT hdiam
    exact ⟨hlam, Q_pos Y, hQ, hlog, hT.1,
      fun _ ht _ hu => (candidates_distance_le Y ht hu).trans_lt hdiam,
      fun _ hp => mean_primes_in_model_window hY hp⟩
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

#print axioms q_le_n_eighth_threshold
#print axioms mean_primes_in_model_window
#print axioms coupling_error_threshold
#print axioms lemma26_parameter_threshold

end LambertDigits.Arithmetic.Model.PaperParameter
