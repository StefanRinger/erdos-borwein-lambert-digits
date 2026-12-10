import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSource
import LambertDigits.Pisot.Transfer.MultiplicativeTruncationSource
import LambertDigits.Pisot.Transfer.ActiveSourceMixture

/-! # The exact class mixture for the signed multiplicative model -/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

def multiplicativeMixedMass {a : ℕ} (d : MStarData a) (η c : ℝ) (Y : ℕ) :
    Fin (frameworkModulus (multiplicativeD Y)) × ℕ → ℝ :=
  uniformMixedMass (multiplicativeMassNat d η c Y)

def multiplicativeMixedSource (η c : ℝ) (Y : ℕ)
    (x : Fin (frameworkModulus (multiplicativeD Y)) × ℕ) : ℕ :=
  multiplicativeSourceNat η c Y x.1 x.2

theorem multiplicative_mixed_mass_nonneg {a : ℕ} (d : MStarData a) (η c : ℝ) (Y : ℕ) :
    ∀ x, 0 ≤ multiplicativeMixedMass d η c Y x :=
  uniform_mixed_mass_nonneg _ (multiplicative_mass_nat_nonneg d η c Y)

theorem multiplicative_mixed_mass_has_sum {a : ℕ} (d : MStarData a) (η c : ℝ) (Y : ℕ) :
    HasSum (multiplicativeMixedMass d η c Y) 1 :=
  uniform_mixed_mass_has_sum (framework_modulus_pos _) _
    (multiplicative_mass_nat_nonneg d η c Y) (multiplicative_mass_nat_has_sum d η c Y)

theorem eventually_multiplicative_mixed_source_point_mass {a : ℕ} (d : MStarData a)
    {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d η c Y) (multiplicativeMixedSource η c Y) =
        LambertDigits.Arithmetic.Model.pointMass (multiplicativeN Y) (frameworkModulus (multiplicativeD Y)) := by
  filter_upwards [eventually_multiplicative_model d hη hc] with Y hY
  exact image_mass_residue_classes_mixture _ (framework_modulus_pos _)
    (multiplicativeMassNat d η c Y) (multiplicative_mass_nat_nonneg d η c Y)
    (multiplicative_mass_nat_has_sum d η c Y) (multiplicativeSourceNat η c Y)
    (fun s => multiplicative_source_nat_uniform d η c Y s (hY s))

theorem eventually_multiplicative_mixed_source_samples_mass {a : ℕ} (d : MStarData a)
    {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop,
      imageMass (multiplicativeMixedMass d η c Y) (multiplicativeMixedSource η c Y) =
        samplesMass (multiplicativeArithmeticSourceSample Y) := by
  filter_upwards [eventually_multiplicative_mixed_source_point_mass d hη hc,
    eventually_multiplicativeArithmeticSourceSample] with Y hY hS
  rw [hY]
  funext n
  rw [samplesMass, hS.1, hS.2]
  by_cases hn : n ∈ LambertDigits.Arithmetic.Model.sample (multiplicativeN Y)
  · exact (if_pos hn).symm
  · simp only [LambertDigits.Arithmetic.Model.pointMass, hn, if_false]

theorem eventually_multiplicative_mixed_source_conditional_entropy {α γ : Type*}
    {a : ℕ} (d : MStarData a) {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ Y : ℕ in atTop, ∀ (U : ℕ → α) (V : ℕ → γ),
      conditionalEntropyBit (multiplicativeMixedMass d η c Y)
        (fun x => U (multiplicativeMixedSource η c Y x))
        (fun x => V (multiplicativeMixedSource η c Y x)) =
      conditionalEntropyBit (samplesMass (multiplicativeArithmeticSourceSample Y)) U V := by
  filter_upwards [eventually_multiplicative_mixed_source_samples_mass d hη hc] with Y hY U V
  exact conditional_entropy_bit_source_law (multiplicative_mixed_mass_has_sum d η c Y).summable
    (multiplicativeMixedSource η c Y) (multiplicativeArithmeticSourceSample Y) hY U V

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.eventually_multiplicative_mixed_source_conditional_entropy
