import LambertDigits.Rates.Pisot.Arithmetic.Model
import LambertDigits.Rates.Pisot.Arithmetic.ScaleBounds
import LambertDigits.Rates.Pisot.Arithmetic.Source

noncomputable section
open Filter Finset Real LambertDigits.Foundations.Entropy LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

/-- The existing signed sieve at the literal active parameters. -/
theorem eventually_multiplicative_model (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d padding Y)),
      Nonempty (multiplicativeCoupling d padding Y s) := by
  obtain ⟨N₀, xi₀, _hN₀, _hxi₀, hmodel⟩ := LambertDigits.Sieve.model_lemma26_integer
  filter_upwards [(LambertDigits.Rates.Arithmetic.N_tendsto d).eventually_ge_atTop N₀,
    (LambertDigits.Rates.Arithmetic.lambda_tendsto d).eventually_ge_atTop xi₀,
    eventually_lambda_le_loglog_sample d padding hpadding,
    eventually_modulus_le_sample_rpow d padding hpadding (1 / 8) (by norm_num),
    eventually_window_card_le_cube d padding hpadding, eventually_window_diameter_lt d padding hpadding,
    eventually_prime_conditions d padding hpadding] with Y hN hl hupper hQ hcard hdiam hp
  exact hmodel (multiplicativeN d padding Y) (multiplicativeLambda d padding Y) hN hl hupper
    (frameworkModulus (multiplicativeD d padding Y)) (framework_modulus_pos _) hQ
    (multiplicativeShifts d padding Y) (multiplicativePrimes d padding Y) hcard hdiam hp

/-- All concrete coupled-source fields are supplied by the actual signed sieve. -/
theorem eventually_multiplicative_source_fields (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d padding Y)),
      (∀ ω, 0 ≤ multiplicativeMassNat d padding Y s ω) ∧
      HasSum (multiplicativeMassNat d padding Y s) 1 ∧
      imageMass (multiplicativeMassNat d padding Y s) (multiplicativeSourceNat d padding Y s) =
        uniformMass (residueClassesSample (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) s) ∧
      finiteEntropy (multiplicativeMassNat d padding Y s) (multiplicativeZStarNat d padding Y s) ∧
      (∑' ω, if multiplicativeZNat d padding Y s ω ≠ multiplicativeZStarNat d padding Y s ω
        then multiplicativeMassNat d padding Y s ω else 0) ≤
          4 / multiplicativeLambda d padding Y ^ (4 : ℕ) := by
  filter_upwards [eventually_multiplicative_model d padding hpadding] with Y hY s
  exact ⟨multiplicative_mass_nat_nonneg d padding Y s, multiplicative_mass_nat_has_sum d padding Y s,
    multiplicative_source_nat_uniform d padding Y s (hY s),
    multiplicative_z_star_nat_finite_entropy d padding Y s (hY s),
    multiplicative_coupling_error_nat d padding Y s (hY s)⟩

#print axioms eventually_multiplicative_model
#print axioms eventually_multiplicative_source_fields
end LambertDigits.Rates.Pisot.Arithmetic
