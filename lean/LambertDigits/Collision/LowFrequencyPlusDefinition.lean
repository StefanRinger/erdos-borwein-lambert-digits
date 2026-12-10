import LambertDigits.Collision.LowFrequencyDefinition

/-!
# The actual low frequency sum in the optional plus case

The Fourier defect for `n+ω(n)` has the reflected sign of the source
gap b. All definitions use the actual arithmetic source; the kernel
already includes the factor 1/L₀.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators

namespace LambertDigits.Collision

def omegaPlusDefect (n b : ℕ) : ℤ :=
  (LambertDigits.Arithmetic.Model.omega (n + b) : ℤ) - (LambertDigits.Arithmetic.Model.omega n : ℤ) + (b : ℤ)

def plusPhasesMean (θ : ℝ) (b : ℕ) (u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
    ePhase (θ * (omegaPlusDefect n b : ℝ))

def fullPlusContribution (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), ∫ θ, plusPhasesMean θ b u ∂frequencyMass

def deepPlusContribution (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X), ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
    kernel (L₀ X) (omegaPlusDefect n b : ℝ)

theorem plus_phases_mean_continuous (b : ℕ) (u : ℝ) :
    Continuous (fun θ => plusPhasesMean θ b u) := by
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact continuous_ePhase.comp (continuous_id.mul continuous_const)

end LambertDigits.Collision
