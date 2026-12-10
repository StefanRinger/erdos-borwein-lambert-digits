import LambertDigits.Collision.LowFrequencyDefinition
import LambertDigits.Collision.MarkTest
import LambertDigits.Collision.PeriodicMarks

/-!
# The actual marked frequency and kernel sum

Paper 2425–2498. Both sources carry the actual mark. All quantities
H,L₀ remain tied to X during the inner source and scale averages.
This definition module does not import the central assumptions file.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.Collision

def tauDefect (n b : ℕ) : ℤ :=
  (LambertDigits.Digits.Laws.vTau (n + b) : ℤ) - (LambertDigits.Digits.Laws.vTau n : ℤ) - (b : ℤ)

theorem markClassIndicator_mul (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (n b : ℕ) :
    markClassIndicator R γ n * markClassIndicator R γ (n + b) =
      (truePairMarkIndicator R γ b n : ℂ) := by
  simp only [markClassIndicator, truePairMarkIndicator]
  split_ifs <;> norm_num <;> aesop

def tauPhasesMean (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (θ : ℝ) (b : ℕ) (u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
    (truePairMarkIndicator R γ b n : ℂ) * ePhase (θ * (tauDefect n b : ℝ))

def fullTauContribution (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), ∫ θ, tauPhasesMean R γ θ b u ∂frequencyMass

def deepTauContribution (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (H X), ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
    (truePairMarkIndicator R γ b n : ℂ) * kernel (L₀ X) (tauDefect n b : ℝ)

theorem tau_phases_mean_continuous (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b : ℕ) (u : ℝ) : Continuous (fun θ => tauPhasesMean R γ θ b u) := by
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

end LambertDigits.Collision
