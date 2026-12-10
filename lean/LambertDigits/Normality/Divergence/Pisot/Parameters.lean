import LambertDigits.Foundations.Entropy.FrameworkData
import LambertDigits.Normality.Divergence.Exponential.ActiveParameters
import LambertDigits.Normality.Divergence.Pisot.GrowthRescale
import LambertDigits.Normality.Divergence.Exponential.WindowScales

/-! Literal active parameters for the signed Pisot source. The chosen datum
may have its admissible growth constant enlarged by GrowthRescale; every
coefficient and every active output scale is then unchanged. -/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Pisot
variable {a : ℕ}

abbrev multiplicativeLambda := @Exponential.ActiveParameters.lambda
abbrev multiplicativeNu := @Exponential.ActiveParameters.nu
abbrev multiplicativeD := @Exponential.ActiveParameters.D
abbrev multiplicativeN := @Exponential.ActiveParameters.N
abbrev multiplicativeEll := @Exponential.ActiveParameters.ell
abbrev multiplicativeH (d : MStarDataDiv a) (Y : ℕ) := d.tailPaddingNat 2 Y
abbrev multiplicativeLPrime (d : MStarDataDiv a) (Y : ℕ) := d.truncationLengthNat 2 Y
abbrev multiplicativePrimes := @Exponential.ActiveParameters.primes
abbrev multiplicativeModelMass := @Exponential.ActiveParameters.mu

/-- Paper: thm:J (Theorem 7.1), the entire signed common reading window. -/
def multiplicativeShifts (d : MStarDataDiv a) (Y : ℕ) : Finset ℤ :=
  Icc (-(((multiplicativeH d Y + 1) * multiplicativeD d Y : ℕ) : ℤ))
    (((multiplicativeD d Y * (multiplicativeEll d Y + multiplicativeH d Y + 1) : ℕ) : ℤ))

/-- Paper: thm:J (Theorem 7.1), exact cardinality of the actual signed window. -/
theorem multiplicative_shifts_card (d : MStarDataDiv a) (Y : ℕ) :
    (multiplicativeShifts d Y).card =
      multiplicativeD d Y * (multiplicativeEll d Y + 2 * multiplicativeH d Y + 2) + 1 := by
  rw [multiplicativeShifts, Int.card_Icc]
  have heq : (((multiplicativeD d Y *
      (multiplicativeEll d Y + multiplicativeH d Y + 1) : ℕ) : ℤ) + 1 -
      -(((multiplicativeH d Y + 1) * multiplicativeD d Y : ℕ) : ℤ)) =
      ((multiplicativeD d Y * (multiplicativeEll d Y + 2 * multiplicativeH d Y + 2) + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]

/-- Paper: thm:J (Theorem 7.1), diameter of the actual signed window. -/
theorem multiplicative_shifts_diameter (d : MStarDataDiv a) (Y : ℕ)
    {t u : ℤ} (ht : t ∈ multiplicativeShifts d Y)
    (hu : u ∈ multiplicativeShifts d Y) :
    |(t : ℝ) - u| ≤ (multiplicativeD d Y : ℝ) *
      ((multiplicativeEll d Y : ℝ) + 2 * multiplicativeH d Y + 2) := by
  obtain ⟨htl, htu⟩ := mem_Icc.mp ht
  obtain ⟨hul, huu⟩ := mem_Icc.mp hu
  have htl' : -(((multiplicativeH d Y : ℝ) + 1) * multiplicativeD d Y) ≤ t := by exact_mod_cast htl
  have htu' : (t : ℝ) ≤ (multiplicativeD d Y : ℝ) *
      ((multiplicativeEll d Y : ℝ) + multiplicativeH d Y + 1) := by exact_mod_cast htu
  have hul' : -(((multiplicativeH d Y : ℝ) + 1) * multiplicativeD d Y) ≤ u := by exact_mod_cast hul
  have huu' : (u : ℝ) ≤ (multiplicativeD d Y : ℝ) *
      ((multiplicativeEll d Y : ℝ) + multiplicativeH d Y + 1) := by exact_mod_cast huu
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Paper: thm:J (Theorem 7.1), the common origin belongs to the signed source. -/
theorem multiplicative_shifts_zero_mem (d : MStarDataDiv a) (Y : ℕ) :
    (0 : ℤ) ∈ multiplicativeShifts d Y := by
  apply mem_Icc.mpr
  constructor <;> omega

/-- Paper: thm:J (Theorem 7.1), the two descriptions of the CRT modulus coincide. -/
theorem framework_modulus_eq_dilation_crt_modulus (D : ℕ) :
    frameworkModulus D = LambertDigits.Digits.Foundation.EntropyTransfer.dilationCRTModulus D := by
  have hp : (range (D + 1)).filter Nat.Prime = D.primesLE := by
    ext p
    constructor
    · intro h
      obtain ⟨hD, hprime⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primesLE.mpr ⟨by have := mem_range.mp hD; omega, hprime⟩
    · intro h
      obtain ⟨hD, hprime⟩ := Nat.mem_primesLE.mp h
      exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩
  simp only [frameworkModulus, LambertDigits.Digits.Foundation.EntropyTransfer.dilationCRTModulus,
    LambertDigits.Digits.Foundation.EntropyTransfer.dilationLcm, LambertDigits.Arithmetic.Model.divisorModulus, hp]

/-- Paper: thm:J (Theorem 7.1), the actual sample size remains D times Y. -/
theorem multiplicative_n_cast (d : MStarDataDiv a) (Y : ℕ) :
    (multiplicativeN d Y : ℝ) = d.activeSampleSize (Y : ℝ) :=
  Exponential.ActiveParameters.N_cast d Y

/-- Paper: thm:J (Theorem 7.1), exact identification of the forward prime window. -/
theorem multiplicative_primes_eq_reference (d : MStarDataDiv a) (Y : ℕ) :
    multiplicativePrimes d Y =
      LambertDigits.Resonance.ZeroBlocks.activePrimeWindow d.P₀
        (Exponential.ActiveParameters.w d Y) (Exponential.ActiveParameters.z d Y) :=
  Exponential.ActiveParameters.primes_eq_window d Y

/-- Paper: thm:J (Theorem 7.1), the actual active mass has limiting ratio one. -/
theorem multiplicative_model_mass_div_lambda_tendsto (d : MStarDataDiv a) :
    Tendsto (fun Y => multiplicativeModelMass d Y / multiplicativeLambda d Y)
      atTop (𝓝 1) := Exponential.ActiveParameters.mu_div_lambda_tendsto d

/-- Paper: thm:J (Theorem 7.1), the actual active mass diverges without density. -/
theorem multiplicative_model_mass_tendsto (d : MStarDataDiv a) :
    Tendsto (multiplicativeModelMass d) atTop atTop :=
  Exponential.ActiveParameters.mu_tendsto d

#print axioms multiplicative_shifts_card
#print axioms multiplicative_model_mass_div_lambda_tendsto
end LambertDigits.Normality.Divergence.Pisot
