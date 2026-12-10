import LambertDigits.Resonance.SplitCoverage
import LambertDigits.Resonance.SplitMeans
import LambertDigits.Resonance.CoverageScales

/-! # Parameters for the two-class selection -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {a : Fin 2 → ℕ} (d : MultiValueData a)

def minor (Y : ℕ) := min (d.classWindowMass (Y : ℝ) 0) (d.classWindowMass (Y : ℝ) 1)

def scales (c r t : ℕ) : Scales where
  c := c
  r := r
  t := t
  ε := 1
  guard := 8 * (t : ℝ)
  hit := hitConstant t
  k := fun Y => log (16 * (L0 d.majorantModel Y : ℝ) * sqrt (minor d Y)) / log c
  θ := fun Y => 13 / (fixedRadiusPoissonConstant 4 * sqrt (minor d Y))

end LambertDigits.Resonance.Lattice.SplitPoisson
