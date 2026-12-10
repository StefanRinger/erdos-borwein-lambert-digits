import LambertDigits.MultiValue.Model.Pisot.ModelBounds
import LambertDigits.Normality.Divergence.Pisot.SourceMixture
import LambertDigits.Normality.Divergence.PisotSourceGeometry
import LambertDigits.Foundations.Canonical.Foundations_Entropy.MixtureEntropy
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly

/-! Exact class mixture for the full signed arithmetic coupling. -/
noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy
open scoped Classical BigOperators Topology
namespace LambertDigits.MultiValue.Model.Pisot
open LambertDigits.Normality.Divergence.Pisot (image_mass_residue_classes_mixture framework_modulus_eq_dilation_crt_modulus)
set_option backward.isDefEq.respectTransparency false

/-- The actual uniformly mixed source.
-/
def multiplicativeMixedMass {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ) :
    Fin (frameworkModulus (multiplicativeD d Y)) × ℕ → ℝ :=
  uniformMixedMass (multiplicativeMassNat d Y)

/-- Its original integer coordinate.
-/
def multiplicativeMixedSource {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ)
    (x : Fin (frameworkModulus (multiplicativeD d Y)) × ℕ) : ℕ :=
  multiplicativeSourceNat d Y x.1 x.2

/-- Positivity of the actual mixed law.
-/
theorem multiplicative_mixed_mass_nonneg {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ) :
    ∀ x, 0 ≤ multiplicativeMixedMass d Y x :=
  uniform_mixed_mass_nonneg _ (multiplicative_mass_nat_nonneg d Y)

/-- The mixed law has total mass one.
-/
theorem multiplicative_mixed_mass_has_sum {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) (Y : ℕ) :
    HasSum (multiplicativeMixedMass d Y) 1 :=
  uniform_mixed_mass_has_sum (framework_modulus_pos _) _
    (multiplicative_mass_nat_nonneg d Y) (multiplicative_mass_nat_has_sum d Y)

/-- Exact two-stage arithmetic marginal.
-/
theorem eventually_multiplicative_mixed_source_point_mass {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d Y) (multiplicativeMixedSource d Y) =
        LambertDigits.Arithmetic.Model.pointMass (multiplicativeN d Y) (frameworkModulus (multiplicativeD d Y)) := by
  filter_upwards [eventually_multiplicative_model d] with Y hY
  exact image_mass_residue_classes_mixture _ (framework_modulus_pos _)
    (multiplicativeMassNat d Y) (multiplicative_mass_nat_nonneg d Y)
    (multiplicative_mass_nat_has_sum d Y) (multiplicativeSourceNat d Y)
    (fun s => multiplicative_source_nat_uniform d Y s (hY s))

/-- The exact finite source used in M3.
-/
theorem eventually_multiplicative_mixed_source_samples_mass {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d Y) (multiplicativeMixedSource d Y) =
        samplesMass (d.majorantModel.pisotArithmeticSourceSample Y) := by
  filter_upwards [eventually_multiplicative_mixed_source_point_mass d,
    d.majorantModel.eventually_pisotArithmeticSourceSample] with Y hY hS
  rw [hY]
  funext n
  rw [samplesMass, hS.1, hS.2]
  rw [framework_modulus_eq_dilation_crt_modulus]
  by_cases hn : n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN d Y)
  · exact (if_pos hn).symm
  · simp only [LambertDigits.Arithmetic.Model.pointMass, hn, if_false]

/-- Conditional entropy transported through
    exactly the same common arithmetic source, without independence.
-/
theorem eventually_multiplicative_mixed_source_conditional_entropy {α γ : Type*}
    {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) :
    ∀ᶠ Y : ℕ in atTop, ∀ (U : ℕ → α) (V : ℕ → γ),
      conditionalEntropyBit (multiplicativeMixedMass d Y)
        (fun x => U (multiplicativeMixedSource d Y x))
        (fun x => V (multiplicativeMixedSource d Y x)) =
      conditionalEntropyBit (samplesMass (d.majorantModel.pisotArithmeticSourceSample Y)) U V := by
  filter_upwards [eventually_multiplicative_mixed_source_samples_mass d] with Y hY U V
  exact conditional_entropy_bit_source_law (multiplicative_mixed_mass_has_sum d Y).summable
    (multiplicativeMixedSource d Y) (d.majorantModel.pisotArithmeticSourceSample Y) hY U V

#print axioms eventually_multiplicative_mixed_source_conditional_entropy
end LambertDigits.MultiValue.Model.Pisot
