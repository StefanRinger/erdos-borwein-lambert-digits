import LambertDigits.Pisot.Rates.EffectiveSignedModel
import LambertDigits.Pisot.Rates.EffectiveScales
import LambertDigits.Rates.Pisot.Arithmetic.ModelBounds
import LambertDigits.Rates.Pisot.Arithmetic.ForwardModelBounds

/-! # The complete signed and forward models above one explicit mass -/

noncomputable section
open Finset Real LambertDigits.Normality.Divergence LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open LambertDigits.Foundations.Entropy LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Rates.EffectiveSieve
open scoped Classical

namespace LambertDigits.Pisot.Rates
variable {a : ℕ}

/-- The actual active-prime window passes the explicit sieve tests. -/
theorem signed_prime_conditions_of_mass (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y) :
    ∀ p ∈ multiplicativePrimes d padding Y,
      p.Prime ∧ (lambda d Y)^12 < (p : ℝ) ∧
      (p : ℝ) ≤ (N d Y : ℝ)^(((lambda d Y)^4)⁻¹) ∧
      p.Coprime (frameworkModulus (multiplicativeD d padding Y)) := by
  intro p hp
  obtain ⟨hpp, hpactive, hlo, hhi⟩ := (mem_primes d Y p).mp hp
  have hD := LambertDigits.Rates.Effective.dilation_le_small_cutoff d 2 Y
    (signed_arithmetic_old_tests d padding Y hmass)
  have hnat : w d Y < p :=
    ((LambertDigits.Resonance.ZeroBlocks.mem_activePrimeWindow d.P₀ (w d Y) p (z d Y)).mp hp).2.2.1
  refine ⟨hpp, hlo, hhi, ?_⟩
  rw [modulus_eq_active]
  exact (dilationCRTModulus_coprime_large_prime hpp (hD.trans_lt hnat)).symm

/-- `thm:rate-pisot`: the actual integer-shift coupling
exists at every scale above the explicit arithmetic mass.
-/
theorem signed_model_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y)
    (s : Fin (frameworkModulus (multiplicativeD d padding Y))) :
    Nonempty (multiplicativeCoupling d padding Y s) := by
  have ha := signed_arithmetic_old_tests d padding Y hmass
  obtain ⟨hN, hξ, hwindow⟩ := effective_model_parameter_bounds_at d Y
    (LambertDigits.Rates.Effective.mass_ge_exp401 d 2 Y ha)
  have hQ : (frameworkModulus (multiplicativeD d padding Y) : ℝ)
      ≤ (N d Y : ℝ)^(1/8 : ℝ) := by
    simpa only [modulus_eq_active] using LambertDigits.Rates.Effective.modulus_eighth_bound d 2 Y ha
  exact integer_model_explicit (N d Y) (lambda d Y) hN hξ
    (lambda_le_two_loglog_N_at d Y (LambertDigits.Rates.Effective.mass_ge_4096 d 2 Y ha))
    _ (framework_modulus_pos _) hQ _ _ (signed_window_card_of_mass d hpadding Y hmass)
    hwindow (fun _ ht _ hu => signed_window_diameter_of_mass d hpadding Y hmass ht hu)
    (signed_prime_conditions_of_mass d padding Y hmass) s

/-- `thm:rate-pisot`: the full forward count vector has
the same explicit error at every scale above the arithmetic mass.
-/
theorem forward_model_of_mass (d : MStarDataDiv a) {padding : ℝ}
    (hpadding : 0 ≤ padding) (theta : ℕ → ℝ)
    (pivot : multiplicativePivotSelection d padding) (Y : ℕ)
    (hmass : signedArithmeticMassThreshold d padding ≤ lambda d Y)
    (s : Fin (Q d Y)) :
    countableTV (apLaw ((multiplicativeArithmeticData d padding theta pivot).counts Y)
      (multiplicativeN d padding Y) (Q d Y) s.val)
      ((multiplicativeArithmeticData d padding theta pivot).reference Y)
      ≤ 4/(lambda d Y)^4 := by
  have ha := signed_arithmetic_old_tests d padding Y hmass
  obtain ⟨hN, hξ, hwindow⟩ := effective_model_parameter_bounds_at d Y
    (LambertDigits.Rates.Effective.mass_ge_exp401 d 2 Y ha)
  have hdim : ((multiplicativeD d padding Y*(multiplicativeLPrime d padding Y+1)+1 : ℕ) : ℝ)
      ≤ (lambda d Y)^3 :=
    (Nat.cast_le.mpr (forwardDimension_le_signed_card d padding Y)).trans
      (signed_window_card_of_mass d hpadding Y hmass)
  apply fullCounts_model_explicit (N d Y) (lambda d Y) hN hξ
    (lambda_le_two_loglog_N_at d Y (LambertDigits.Rates.Effective.mass_ge_4096 d 2 Y ha))
    (Q d Y) (Q_pos d Y) (LambertDigits.Rates.Effective.modulus_eighth_bound d 2 Y ha)
    _ (multiplicativePrimes d padding Y) hdim hwindow _ s
  simpa only [modulus_eq_active] using signed_prime_conditions_of_mass d padding Y hmass

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.signed_prime_conditions_of_mass
#print axioms LambertDigits.Pisot.Rates.signed_model_of_mass
#print axioms LambertDigits.Pisot.Rates.forward_model_of_mass
