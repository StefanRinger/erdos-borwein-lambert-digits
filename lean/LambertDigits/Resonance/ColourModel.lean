import LambertDigits.Resonance.ColourMass
import LambertDigits.Resonance.CoverageScales

/-! # Colour cards and reserves before testing membership -/

noncomputable section
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open Colour

variable {a : Fin 2 → ℕ} (S : Scales) (d : MultiValueData a)

def colourModel (Y j : ℕ) :=
  tagged (mu d.majorantModel Y) (d.classWindowMass Y 1) S.r j (vbar d Y)

def colourReserve (Y : ℕ) (u : ℤ) :=
  modelReserve ((S.grid d Y).b u) (S.H d Y) S.t (L0 d.majorantModel Y)

end LambertDigits.Resonance.Lattice.Scales
