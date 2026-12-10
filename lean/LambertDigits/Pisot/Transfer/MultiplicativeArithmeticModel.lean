import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticScales
import LambertDigits.Pisot.Transfer.ActiveSource
import LambertDigits.Resonance.ZeroBlocks.Definitions

/-! # The genuine signed one-color sieve model for the MStar class -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

def multiplicativePrimes {a : ℕ} (d : MStarData a) (Y : ℕ) : Finset ℕ :=
  (multiplicativeFullWindow Y).filter (fun p => p ∈ d.P₀)

def multiplicativeModelMass {a : ℕ} (d : MStarData a) (Y : ℕ) : ℝ :=
  ∑ p ∈ multiplicativePrimes d Y, (p : ℝ)⁻¹

theorem multiplicative_model_mass_nonneg {a : ℕ} (d : MStarData a) (Y : ℕ) :
    0 ≤ multiplicativeModelMass d Y := by
  unfold multiplicativeModelMass
  positivity

theorem mem_multiplicative_primes {a : ℕ} (d : MStarData a) (Y p : ℕ) :
    p ∈ multiplicativePrimes d Y ↔ p.Prime ∧
      multiplicativeLambda Y ^ (12 : ℕ) < (p : ℝ) ∧
      (p : ℝ) ≤ (multiplicativeN Y : ℝ) ^ ((multiplicativeLambda Y ^ (4 : ℕ))⁻¹) ∧ p ∈ d.P₀ := by
  have hU : 0 ≤ (multiplicativeN Y : ℝ) ^ ((multiplicativeLambda Y ^ (4 : ℕ))⁻¹) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [multiplicativePrimes, multiplicativeFullWindow,
    MultiplicativeReal.multiplicativeFullWindow, mem_filter, Nat.mem_primesLE,
    ← multiplicative_n_cast, Nat.le_floor_iff hU]
  tauto

theorem eventually_multiplicative_primes_conditions {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y : ℕ in atTop, ∀ p ∈ multiplicativePrimes d Y,
      p.Prime ∧ multiplicativeLambda Y ^ (12 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ (multiplicativeN Y : ℝ) ^ ((multiplicativeLambda Y ^ (4 : ℕ))⁻¹) ∧
        p.Coprime (frameworkModulus (multiplicativeD Y)) := by
  filter_upwards [multiplicative_lambda_tendsto.eventually_ge_atTop 1,
    multiplicative_nu_tendsto.eventually_ge_atTop 16] with Y hl hn p hp
  obtain ⟨hpP, hpL, hpU, _⟩ := (mem_multiplicative_primes d Y p).mp hp
  have hD := LambertDigits.Arithmetic.Model.PaperParameter.D_le_quarter_lambda (by linarith : 0 < multiplicativeLambda Y) hn
  have hpower : multiplicativeLambda Y ≤ multiplicativeLambda Y ^ (12 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ 12)
  have hDp : multiplicativeD Y < p := by
    have hDr : (multiplicativeD Y : ℝ) < p := by linarith
    exact_mod_cast hDr
  exact ⟨hpP, hpL, hpU, prime_coprime_framework_modulus hpP hDp⟩

theorem eventually_multiplicative_modulus_le (r : ℝ) (hr : 0 < r) :
    ∀ᶠ Y : ℕ in atTop,
      (frameworkModulus (multiplicativeD Y) : ℝ) ≤ (multiplicativeN Y : ℝ) ^ r := by
  simpa only [multiplicative_n_cast, Function.comp_def] using
    (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop).eventually
      (LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_le_n_rpow r hr)

theorem eventually_multiplicative_lambda_upper :
    ∀ᶠ Y : ℕ in atTop,
      multiplicativeLambda Y ≤ 2 * log (log (multiplicativeN Y : ℝ)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop :
      Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop).eventually
      LambertDigits.Arithmetic.Model.PaperParameter.eventually_log_log_N_bounds,
    multiplicative_lambda_tendsto.eventually_ge_atTop 0] with Y hN hl
  rw [multiplicative_n_cast]
  linarith [hN.1]

abbrev multiplicativeCoupling {a : ℕ} (d : MStarData a) (eta c : ℝ) (Y : ℕ)
    (s : Fin (frameworkModulus (multiplicativeD Y))) :=
  LambertDigits.Sieve.IntegerModelCoupling (multiplicativeN Y) (multiplicativeLambda Y)
    (frameworkModulus (multiplicativeD Y)) (multiplicativeShifts eta c Y)
    (multiplicativePrimes d Y) s

/-- Exact signed offsets, all retained coefficients, and the original AP
source. The preexisting one-color sieve theorem supplies the coupling. -/
theorem eventually_multiplicative_model {a : ℕ} (d : MStarData a)
    {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD Y)),
      Nonempty (multiplicativeCoupling d eta c Y s) := by
  obtain ⟨N₀, xi₀, _hN₀, _hxi₀, hmodel⟩ := LambertDigits.Sieve.model_lemma26_integer
  filter_upwards [multiplicative_n_tendsto.eventually_ge_atTop N₀,
    multiplicative_lambda_tendsto.eventually_ge_atTop xi₀,
    eventually_multiplicative_lambda_upper,
    eventually_multiplicative_modulus_le (1 / 8) (by norm_num),
    eventually_multiplicative_shifts_card heta hc,
    eventually_multiplicative_shifts_diameter heta hc,
    eventually_multiplicative_primes_conditions d]
    with Y hN hl hupper hQ hcard hdiam hp
  exact hmodel (multiplicativeN Y) (multiplicativeLambda Y) hN hl hupper
    (frameworkModulus (multiplicativeD Y)) (framework_modulus_pos _) hQ
    (multiplicativeShifts eta c Y) (multiplicativePrimes d Y) hcard hdiam hp

theorem multiplicative_sieve_error_tendsto :
    Tendsto (fun Y => 4 / multiplicativeLambda Y ^ (4 : ℕ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp multiplicative_lambda_tendsto)).const_mul 4

theorem multiplicative_modulus_div_n_tendsto :
    Tendsto (fun Y => (frameworkModulus (multiplicativeD Y) : ℝ) / multiplicativeN Y)
      atTop (𝓝 0) := by
  simpa only [multiplicative_n_cast, Function.comp_def] using
    LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_div_n_tendsto.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop)

theorem multiplicative_modulus_plus_d_div_n_tendsto :
    Tendsto (fun Y => ((frameworkModulus (multiplicativeD Y) : ℝ) + multiplicativeD Y) /
      multiplicativeN Y) atTop (𝓝 0) := by
  simpa only [multiplicative_n_cast, Function.comp_def] using
    LambertDigits.Foundations.Entropy.ExampleParameters.framework_modulus_plus_d_div_n_tendsto.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun Y : ℕ => (Y : ℝ)) atTop atTop)

#print axioms eventually_multiplicative_model

end LambertDigits.Pisot.Transfer
