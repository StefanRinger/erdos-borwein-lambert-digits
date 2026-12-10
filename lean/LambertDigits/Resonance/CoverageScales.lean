import LambertDigits.Resonance.CoverageGrid
import LambertDigits.MultiValue.Model.Exponential.AdaptiveCoverage

/-! # Common scale choices for the two lattice constructions -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

/-- Constants, block gap and atom bound. Both constructions use the same arithmetic input. -/
structure Scales where
  c : ℕ
  r : ℕ
  t : ℕ
  ε : ℝ
  guard : ℝ
  hit : ℝ
  k : ℕ → ℝ
  θ : ℕ → ℝ

namespace Scales
variable (S : Scales) {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

def H (Y : ℕ) : ℕ := ⌊S.ε * sqrt (mu d.majorantModel Y)⌋₊

def concentration : ℝ := S.hit / S.t

def reserve : ℝ := S.concentration / (16 * S.r)

def vbar (Y : ℕ) : ℤ := ∑ b : Fin rank, MembershipParameters.center d Y b

def grid (Y : ℕ) : Grid where
  r := S.r
  t := S.t
  H := S.H d Y
  L₀ := L0 d.majorantModel Y
  M := S.t * (mu d.majorantModel Y + (vbar d Y : ℝ))
  k := S.k Y
  guard := S.guard * lambda d.majorantModel Y
  threshold := S.reserve * varrho d.majorantModel Y * S.H d Y

structure Valid : Prop where
  hc : 2 ≤ S.c
  hr : 0 < S.r
  ht : 0 < S.t
  hε : 0 < S.ε
  hε' : S.ε ≤ 1
  hguard : 8 * (S.t : ℝ) ≤ S.guard
  hhit : 0 < S.hit
  lower : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Y in atTop, κ * nu d.majorantModel Y ≤ S.k Y
  upper : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Y in atTop, S.k Y ≤ κ * nu d.majorantModel Y
  positive : ∀ᶠ Y in atTop, 0 < S.θ Y
  gain : Tendsto (fun Y => log (1 / S.θ Y) / S.k Y) atTop (𝓝 (log S.c))

end Scales
end LambertDigits.Resonance.Lattice
