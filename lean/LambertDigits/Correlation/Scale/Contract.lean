import LambertDigits.Foundations.Canonical.LambertDigits.Sieve.Shared.Excess

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open scoped BigOperators Topology

namespace LambertDigits.Correlation.Scale

/-- The target quadratic sum of the marked count for unordered pairs. -/
def tauTarget (R : ℕ) : ℝ :=
  ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2

def minusDeviation (Y : ℝ) : ℝ := LambertDigits.Arithmetic.Model.MinusArray.collisionMean Y - 1 / 2

def tauMean (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (Y : ℝ) : ℝ :=
  (∑ d ∈ fullWords Y, LambertDigits.Sieve.Shared.Ctau R γ ((D Y : ℝ) * Y / d)) /
    ((fullWords Y).card : ℝ)

def tauDeviation (R : ℕ) (Y : ℝ) : ℝ :=
  (∑ γ : LambertDigits.Digits.Laws.OddResidue R, tauMean R γ Y) - tauTarget R

/-- The positive part is taken after the full dilation mean and,
in the marked case, after the mark sum. -/
def collisionFromLog : Prop :=
  ∃ Y : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet Y ∧
    Tendsto (fun u => max 0 (minusDeviation u)) (atTop ⊓ 𝓟 Y) (𝓝 0) ∧
    ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun u => max 0 (tauDeviation R u)) (atTop ⊓ 𝓟 Y) (𝓝 0)

def tauLowerBound : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, -ε ≤ tauDeviation R Y

#print collisionFromLog
#print tauLowerBound
#print axioms tauTarget
#print axioms minusDeviation
#print axioms tauMean
#print axioms tauDeviation
#print axioms collisionFromLog
#print axioms tauLowerBound
end LambertDigits.Correlation.Scale
