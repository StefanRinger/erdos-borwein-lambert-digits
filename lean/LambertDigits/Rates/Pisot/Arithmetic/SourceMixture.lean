import LambertDigits.Rates.Pisot.Arithmetic.ModelBounds
import LambertDigits.Rates.Pisot.Arithmetic.RecoverySource
import LambertDigits.Normality.Divergence.Pisot.SourceMixture

/-! Exact common-source transport at the optimized signed Pisot scale. -/
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Pisot (image_mass_residue_classes_mixture)
open scoped Classical BigOperators Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- The actual uniformly mixed source. -/
def multiplicativeMixedMass {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    Fin (frameworkModulus (multiplicativeD d padding Y)) × ℕ → ℝ :=
  uniformMixedMass (multiplicativeMassNat d padding Y)

/-- Its original integer coordinate. -/
def multiplicativeMixedSource {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ)
    (x : Fin (frameworkModulus (multiplicativeD d padding Y)) × ℕ) : ℕ :=
  multiplicativeSourceNat d padding Y x.1 x.2

/-- Positivity of the actual mixed law. -/
theorem multiplicative_mixed_mass_nonneg {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    ∀ x, 0 ≤ multiplicativeMixedMass d padding Y x :=
  uniform_mixed_mass_nonneg _ (multiplicative_mass_nat_nonneg d padding Y)

/-- The mixed law has total mass one. -/
theorem multiplicative_mixed_mass_has_sum {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (Y : ℕ) :
    HasSum (multiplicativeMixedMass d padding Y) 1 :=
  uniform_mixed_mass_has_sum (framework_modulus_pos _) _
    (multiplicative_mass_nat_nonneg d padding Y) (multiplicative_mass_nat_has_sum d padding Y)

/-- Exact two-stage arithmetic marginal. -/
theorem eventually_multiplicative_mixed_source_point_mass {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d padding Y) (multiplicativeMixedSource d padding Y) =
        LambertDigits.Arithmetic.Model.pointMass (multiplicativeN d padding Y) (frameworkModulus (multiplicativeD d padding Y)) := by
  filter_upwards [eventually_multiplicative_model d padding hpadding] with Y hY
  exact image_mass_residue_classes_mixture _ (framework_modulus_pos _)
    (multiplicativeMassNat d padding Y) (multiplicative_mass_nat_nonneg d padding Y)
    (multiplicative_mass_nat_has_sum d padding Y) (multiplicativeSourceNat d padding Y)
    (fun s => multiplicative_source_nat_uniform d padding Y s (hY s))

/-- The exact finite source used in M3. -/
theorem eventually_multiplicative_mixed_source_samples_mass {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d padding Y) (multiplicativeMixedSource d padding Y) =
        samplesMass (recoverySourceSample d padding Y) := by
  filter_upwards [eventually_multiplicative_mixed_source_point_mass d padding hpadding,
    recoverySourceSample_eventually d padding] with Y hY hS
  rw [hY]
  funext n
  rw [samplesMass, hS.1, hS.2]
  rw [modulus_eq_active]
  by_cases hn : n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN d padding Y)
  · exact (if_pos hn).symm
  · simp only [LambertDigits.Arithmetic.Model.pointMass, hn, if_false]

/-- Conditional entropy transported through
    exactly the same common arithmetic source, without independence. -/
theorem eventually_multiplicative_mixed_source_conditional_entropy {α γ : Type*}
    {a : ℕ} (d : MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y : ℕ in atTop, ∀ (U : ℕ → α) (V : ℕ → γ),
      conditionalEntropyBit (multiplicativeMixedMass d padding Y)
        (fun x => U (multiplicativeMixedSource d padding Y x))
        (fun x => V (multiplicativeMixedSource d padding Y x)) =
      conditionalEntropyBit (samplesMass (recoverySourceSample d padding Y)) U V := by
  filter_upwards [eventually_multiplicative_mixed_source_samples_mass d padding hpadding] with Y hY U V
  exact conditional_entropy_bit_source_law (multiplicative_mixed_mass_has_sum d padding Y).summable
    (multiplicativeMixedSource d padding Y) (recoverySourceSample d padding Y) hY U V

#print axioms eventually_multiplicative_mixed_source_conditional_entropy
end LambertDigits.Rates.Pisot.Arithmetic
