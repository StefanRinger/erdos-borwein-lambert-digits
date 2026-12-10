import LambertDigits.Rates.ArithmeticModel
import LambertDigits.Rates.ArithmeticWindow
import LambertDigits.Normality.Divergence.Pisot.Parameters

/-! # Optimized actual signed Pisot parameters

The dilation is the optimized exp(ν^b), while the signed
padding is an explicit fixed multiple of the original active mass.
-/
noncomputable section
open Finset Filter Real LambertDigits.Foundations.Entropy LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

abbrev multiplicativeLambda (d : MStarDataDiv a) (_padding : ℝ) := LambertDigits.Rates.Arithmetic.lambda d
abbrev multiplicativeNu (d : MStarDataDiv a) (_padding : ℝ) := LambertDigits.Rates.Arithmetic.nu d
abbrev multiplicativeD (d : MStarDataDiv a) (_padding : ℝ) := LambertDigits.Rates.Arithmetic.D d
abbrev multiplicativeN (d : MStarDataDiv a) (_padding : ℝ) := LambertDigits.Rates.Arithmetic.N d
abbrev multiplicativeEll (d : MStarDataDiv a) (_padding : ℝ) := LambertDigits.Rates.Arithmetic.ell d
abbrev multiplicativePrimes (d : MStarDataDiv a) (_padding : ℝ) := LambertDigits.Rates.Arithmetic.primes d
abbrev multiplicativeModelMass (d : MStarDataDiv a) (_padding : ℝ) := LambertDigits.Rates.Arithmetic.mu d

/-- The literal signed tail padding at the optimized arithmetic scale. -/
def multiplicativeH (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) : ℕ :=
  ⌈padding * multiplicativeLambda d padding Y⌉₊

/-- The literal forward reading length including the signed tail padding. -/
def multiplicativeLPrime (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) : ℕ :=
  multiplicativeEll d padding Y + multiplicativeH d padding Y

/-- The entire signed common reading window. -/
def multiplicativeShifts (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) : Finset ℤ :=
  Icc (-(((multiplicativeH d padding Y + 1) * multiplicativeD d padding Y : ℕ) : ℤ))
    (((multiplicativeD d padding Y * (multiplicativeEll d padding Y + multiplicativeH d padding Y + 1) : ℕ) : ℤ))

/-- Exact cardinality of the actual signed window. -/
theorem multiplicative_shifts_card (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    (multiplicativeShifts d padding Y).card =
      multiplicativeD d padding Y * (multiplicativeEll d padding Y + 2 * multiplicativeH d padding Y + 2) + 1 := by
  rw [multiplicativeShifts, Int.card_Icc]
  have heq : (((multiplicativeD d padding Y *
      (multiplicativeEll d padding Y + multiplicativeH d padding Y + 1) : ℕ) : ℤ) + 1 -
      -(((multiplicativeH d padding Y + 1) * multiplicativeD d padding Y : ℕ) : ℤ)) =
      ((multiplicativeD d padding Y * (multiplicativeEll d padding Y + 2 * multiplicativeH d padding Y + 2) + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]

/-- Diameter of the actual signed window. -/
theorem multiplicative_shifts_diameter (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    {t u : ℤ} (ht : t ∈ multiplicativeShifts d padding Y)
    (hu : u ∈ multiplicativeShifts d padding Y) :
    |(t : ℝ) - u| ≤ (multiplicativeD d padding Y : ℝ) *
      ((multiplicativeEll d padding Y : ℝ) + 2 * multiplicativeH d padding Y + 2) := by
  obtain ⟨htl, htu⟩ := mem_Icc.mp ht
  obtain ⟨hul, huu⟩ := mem_Icc.mp hu
  have htl' : -(((multiplicativeH d padding Y : ℝ) + 1) * multiplicativeD d padding Y) ≤ t := by exact_mod_cast htl
  have htu' : (t : ℝ) ≤ (multiplicativeD d padding Y : ℝ) *
      ((multiplicativeEll d padding Y : ℝ) + multiplicativeH d padding Y + 1) := by exact_mod_cast htu
  have hul' : -(((multiplicativeH d padding Y : ℝ) + 1) * multiplicativeD d padding Y) ≤ u := by exact_mod_cast hul
  have huu' : (u : ℝ) ≤ (multiplicativeD d padding Y : ℝ) *
      ((multiplicativeEll d padding Y : ℝ) + multiplicativeH d padding Y + 1) := by exact_mod_cast huu
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The common origin belongs to the signed source. -/
theorem multiplicative_shifts_zero_mem (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    (0 : ℤ) ∈ multiplicativeShifts d padding Y := by
  apply mem_Icc.mpr
  constructor <;> omega

/-- The optimized signed source uses exactly the original framework modulus. -/
theorem framework_modulus_eq_dilation_crt_modulus (D : ℕ) :
    frameworkModulus D = LambertDigits.Digits.Foundation.EntropyTransfer.dilationCRTModulus D :=
  LambertDigits.Normality.Divergence.Pisot.framework_modulus_eq_dilation_crt_modulus D

theorem modulus_eq_active (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    frameworkModulus (multiplicativeD d padding Y) = LambertDigits.Rates.Arithmetic.Q d Y :=
  framework_modulus_eq_dilation_crt_modulus _

theorem multiplicative_model_mass_nonneg (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    0 ≤ multiplicativeModelMass d padding Y := LambertDigits.Rates.Arithmetic.mu_nonneg d Y

theorem multiplicative_model_mass_eq_sum (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    multiplicativeModelMass d padding Y = ∑ p ∈ multiplicativePrimes d padding Y, (p:ℝ)⁻¹ := rfl

theorem multiplicative_model_mass_tendsto (d : MStarDataDiv a) (padding : ℝ) :
    Tendsto (multiplicativeModelMass d padding) atTop atTop := LambertDigits.Rates.Arithmetic.mu_tendsto d

#print axioms multiplicative_shifts_card
#print axioms multiplicative_model_mass_tendsto
end LambertDigits.Rates.Pisot.Arithmetic
