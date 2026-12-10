import LambertDigits.Collision.TestFunctions
import LambertDigits.Collision.FrequencyRates
import LambertDigits.Collision.KernelPoisson
import LambertDigits.Collision.CorrelationIntegrability

/-!
# The actual low frequency sum in the minus case

Definitions without literature or model assumptions. In particular,
this module does not import the assumptions module, so its remaining
intermediate steps can refer precisely to the concrete kernel sum.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators

namespace LambertDigits.Collision

def omegaDefect (n b : ℕ) : ℤ :=
  (LambertDigits.Arithmetic.Model.omega (n + b) : ℤ) - (LambertDigits.Arithmetic.Model.omega n : ℤ) - (b : ℤ)

def omegaPhasesMean (θ : ℝ) (b : ℕ) (u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
    ePhase (θ * (omegaDefect n b : ℝ))

def fullOmegaContribution (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), ∫ θ, omegaPhasesMean θ b u ∂frequencyMass

/-- Paper 2492–2498: the actual source average of the Fourier kernel.
The kernel itself already contains the prefactor 1/L₀. -/
def deepOmegaContribution (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X), ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
    kernel (L₀ X) (omegaDefect n b : ℝ)

theorem omega_phases_mean_continuous (b : ℕ) (u : ℝ) :
    Continuous (fun θ => omegaPhasesMean θ b u) := by
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact continuous_ePhase.comp (continuous_id.mul continuous_const)

end LambertDigits.Collision
