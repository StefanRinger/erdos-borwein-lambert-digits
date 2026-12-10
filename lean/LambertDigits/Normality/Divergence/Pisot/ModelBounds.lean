import LambertDigits.Normality.Divergence.Pisot.Model
import LambertDigits.Normality.Divergence.Pisot.ScaleBounds
import LambertDigits.Normality.Divergence.Pisot.Source

noncomputable section
open Filter Finset Real LambertDigits.Foundations.Entropy
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Pisot
variable {a : ℕ}

/-- Paper: thm:J (Theorem 7.1), the existing signed sieve at the literal active parameters. -/
theorem eventually_multiplicative_model (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d Y)),
      Nonempty (multiplicativeCoupling d Y s) := by
  obtain ⟨N₀, xi₀, _hN₀, _hxi₀, hmodel⟩ := LambertDigits.Sieve.model_lemma26_integer
  filter_upwards [(Exponential.ActiveParameters.N_tendsto d).eventually_ge_atTop N₀,
    (Exponential.ActiveParameters.lambda_tendsto d).eventually_ge_atTop xi₀,
    eventually_lambda_le_loglog_sample d,
    eventually_modulus_le_sample_rpow d (1 / 8) (by norm_num),
    eventually_window_card_le_cube d, eventually_window_diameter_lt d,
    eventually_prime_conditions d] with Y hN hl hupper hQ hcard hdiam hp
  exact hmodel (multiplicativeN d Y) (multiplicativeLambda d Y) hN hl hupper
    (frameworkModulus (multiplicativeD d Y)) (framework_modulus_pos _) hQ
    (multiplicativeShifts d Y) (multiplicativePrimes d Y) hcard hdiam hp

/-- Paper: thm:J (Theorem 7.1), all concrete coupled-source fields are supplied by the actual signed sieve. -/
theorem eventually_multiplicative_source_fields (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d Y)),
      (∀ ω, 0 ≤ multiplicativeMassNat d Y s ω) ∧
      HasSum (multiplicativeMassNat d Y s) 1 ∧
      imageMass (multiplicativeMassNat d Y s) (multiplicativeSourceNat d Y s) =
        uniformMass (residueClassesSample (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) s) ∧
      finiteEntropy (multiplicativeMassNat d Y s) (multiplicativeZStarNat d Y s) ∧
      (∑' ω, if multiplicativeZNat d Y s ω ≠ multiplicativeZStarNat d Y s ω
        then multiplicativeMassNat d Y s ω else 0) ≤
          4 / multiplicativeLambda d Y ^ (4 : ℕ) := by
  filter_upwards [eventually_multiplicative_model d] with Y hY s
  exact ⟨multiplicative_mass_nat_nonneg d Y s, multiplicative_mass_nat_has_sum d Y s,
    multiplicative_source_nat_uniform d Y s (hY s),
    multiplicative_z_star_nat_finite_entropy d Y s (hY s),
    multiplicative_coupling_error_nat d Y s (hY s)⟩

#print axioms eventually_multiplicative_model
#print axioms eventually_multiplicative_source_fields
end LambertDigits.Normality.Divergence.Pisot
