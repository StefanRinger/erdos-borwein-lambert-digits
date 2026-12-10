import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticModel
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PrimeWindowScales

/-! # Exact adapters to the existing arithmetic scales and active mean
-/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

theorem multiplicative_lambda_eq_reference (Y : ℕ) :
    multiplicativeLambda Y = ExponentialParameters.lambda Y := rfl

theorem multiplicative_nu_eq_reference (Y : ℕ) :
    multiplicativeNu Y = ExponentialParameters.nu Y := rfl

theorem framework_modulus_eq_dilation_crt_modulus (D : ℕ) :
    frameworkModulus D = dilationCRTModulus D := by
  have hp : (range (D + 1)).filter Nat.Prime = D.primesLE := by
    ext p
    constructor
    · intro h
      obtain ⟨hD, hprime⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primesLE.mpr ⟨by have := mem_range.mp hD; omega, hprime⟩
    · intro h
      obtain ⟨hD, hprime⟩ := Nat.mem_primesLE.mp h
      exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩
  simp only [frameworkModulus, dilationCRTModulus, dilationLcm, LambertDigits.Arithmetic.Model.divisorModulus, hp]

theorem multiplicative_scales_eq_reference (Y : ℕ) :
    multiplicativeD Y = ExponentialParameters.D Y ∧
    multiplicativeN Y = ExponentialParameters.N Y ∧
    multiplicativeEll Y = ExponentialParameters.ell Y ∧
    frameworkModulus (multiplicativeD Y) = ExponentialParameters.Q Y := by
  exact ⟨rfl, rfl, rfl, framework_modulus_eq_dilation_crt_modulus _⟩

/-- A numerical change of the tail parameter identifies the existing
length. The auxiliary integer 2 occurs only in this scale identity.
-/
def multiplicativeReferenceExponent (eta c : ℝ) : ℝ := eta * c / Real.log 2

theorem multiplicative_reference_exponent_pos {eta c : ℝ} (heta : 0 < eta) (hc : 0 < c) :
    0 < multiplicativeReferenceExponent eta c :=
  div_pos (mul_pos heta hc) (Real.log_pos (by norm_num))

theorem multiplicative_h_eq_reference (eta c : ℝ) (Y : ℕ) :
    multiplicativeH eta c Y =
      ExponentialParameters.H0 (multiplicativeReferenceExponent eta c) 2 Y := by
  unfold multiplicativeH MultiplicativeReal.multiplicativeH ExponentialParameters.H0
    ExponentialParameters.tailFactor multiplicativeReferenceExponent
  congr 1
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp only [Nat.cast_ofNat, div_mul_cancel₀ _ hlog]
  dsimp only [MultiplicativeReal.multiplicativeLambda, ExponentialParameters.lambda]
  ring

theorem multiplicative_l_prime_eq_reference (eta c : ℝ) (Y : ℕ) :
    multiplicativeLPrime eta c Y =
      ExponentialParameters.J (multiplicativeReferenceExponent eta c) 2 Y := by
  change multiplicativeEll Y + multiplicativeH eta c Y = _
  rw [multiplicative_h_eq_reference]
  rfl

theorem multiplicative_primes_eq_reference {a : ℕ} (d : MStarData a) (Y : ℕ) :
    multiplicativePrimes d Y =
      activePrimeWindow d.P₀ (ExponentialParameters.w Y) (ExponentialParameters.z Y) := by
  ext p
  rw [mem_multiplicative_primes, mem_activePrimeWindow]
  have hU : 0 ≤ (multiplicativeN Y : ℝ) ^ ((multiplicativeLambda Y ^ (4 : ℕ))⁻¹) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl : 0 ≤ multiplicativeLambda Y ^ (12 : ℕ) := by positivity
  change (p.Prime ∧ multiplicativeLambda Y ^ (12 : ℕ) < (p : ℝ) ∧
      (p : ℝ) ≤ (multiplicativeN Y : ℝ) ^ ((multiplicativeLambda Y ^ (4 : ℕ))⁻¹) ∧ p ∈ d.P₀) ↔
    (p.Prime ∧ p ∈ d.P₀ ∧ ⌊multiplicativeLambda Y ^ (12 : ℕ)⌋₊ < p ∧
      p ≤ ⌊(multiplicativeN Y : ℝ) ^ ((multiplicativeLambda Y ^ (4 : ℕ))⁻¹)⌋₊)
  rw [Nat.le_floor_iff hU, Nat.floor_lt hl]
  tauto

theorem multiplicative_model_mass_eq_reference {a : ℕ} (d : MStarData a) (Y : ℕ) :
    multiplicativeModelMass d Y = ExponentialParameters.mu d Y := by
  rw [multiplicativeModelMass, multiplicative_primes_eq_reference]
  rfl

theorem multiplicative_model_mass_error {a : ℕ} (d : MStarData a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℕ in atTop,
      |multiplicativeModelMass d Y - d.κ₀ * multiplicativeLambda Y| ≤ C * multiplicativeNu Y := by
  simpa only [multiplicative_model_mass_eq_reference, multiplicative_lambda_eq_reference,
    multiplicative_nu_eq_reference] using ExponentialParameters.mu_error_eventually d

theorem multiplicative_model_mass_div_lambda_tendsto {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => multiplicativeModelMass d Y / multiplicativeLambda Y)
      atTop (𝓝 d.κ₀) := by
  simpa only [multiplicative_model_mass_eq_reference, multiplicative_lambda_eq_reference] using
    ExponentialParameters.mu_div_lambda_tendsto d

theorem multiplicative_model_mass_tendsto {a : ℕ} (d : MStarData a) :
    Tendsto (multiplicativeModelMass d) atTop atTop := by
  have he : multiplicativeModelMass d = ExponentialParameters.mu d :=
    funext (multiplicative_model_mass_eq_reference d)
  rw [he]
  exact ExponentialParameters.mu_tendsto d

theorem eventually_multiplicative_model_mass_bounds {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y : ℕ in atTop,
      d.κ₀ * multiplicativeLambda Y / 2 ≤ multiplicativeModelMass d Y ∧
      multiplicativeModelMass d Y ≤ 2 * d.κ₀ * multiplicativeLambda Y := by
  simpa only [multiplicative_model_mass_eq_reference, multiplicative_lambda_eq_reference] using
    ExponentialParameters.mu_bounds_eventually d

#print axioms multiplicative_model_mass_error

end LambertDigits.Pisot.Transfer
