import LambertDigits.MultiValue.Model.Pisot.Model
import LambertDigits.Normality.Divergence.Pisot.ScaleBounds
import LambertDigits.MultiValue.Model.Pisot.Source

noncomputable section
open Filter Finset Real LambertDigits.Foundations.Entropy
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ}

/-- The existing signed sieve at the literal active parameters.
-/
theorem eventually_multiplicative_model (d : MultiValueData a) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (frameworkModulus (multiplicativeD d Y)),
      Nonempty (multiplicativeCoupling d Y s) := by
  obtain ⟨N₀, xi₀, _hN₀, _hxi₀, hmodel⟩ := LambertDigits.Sieve.model_lemma26_integer_colored
  filter_upwards [(LambertDigits.Normality.Divergence.Exponential.ActiveParameters.N_tendsto d.majorantModel).eventually_ge_atTop N₀,
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.lambda_tendsto d.majorantModel).eventually_ge_atTop xi₀,
    LambertDigits.Normality.Divergence.Pisot.eventually_lambda_le_loglog_sample d.majorantModel,
    LambertDigits.Normality.Divergence.Pisot.eventually_modulus_le_sample_rpow d.majorantModel (1 / 8) (by norm_num),
    LambertDigits.Normality.Divergence.Pisot.eventually_window_card_le_cube d.majorantModel, LambertDigits.Normality.Divergence.Pisot.eventually_window_diameter_lt d.majorantModel,
    LambertDigits.Normality.Divergence.Pisot.eventually_prime_conditions d.majorantModel] with Y hN hl hupper hQ hcard hdiam hp
  exact hmodel (multiplicativeN d Y) (multiplicativeLambda d Y) hN hl hupper
    (frameworkModulus (multiplicativeD d Y)) (framework_modulus_pos _) hQ
    (multiplicativeShifts d Y) (multiplicativePrimes d Y) hcard hdiam hp
    (Fin rank) (multiplicativePrimeColor d Y)

/-- All concrete coupled-source fields are supplied by the actual signed sieve.
-/
theorem eventually_multiplicative_source_fields (d : MultiValueData a) :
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
end LambertDigits.MultiValue.Model.Pisot
