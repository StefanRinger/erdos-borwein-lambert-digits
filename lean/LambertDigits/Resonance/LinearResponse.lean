import LambertDigits.Resonance.LinearDeviation
import LambertDigits.Resonance.LinearSelection
import LambertDigits.Resonance.HeightSelection
import LambertDigits.MultiValue.Model.Exponential.ConcreteMantissas

/-! # The response of a marked card at its assigned site -/

noncomputable section
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

def response (C : ModelData d) (Y s : ℕ) (w : C.Remainder Y s)
    (P : SelectionParameters 2) (x : C.Source Y)
    (V : ∀ c : C.ActualCell Y P, C.ActualCellSites Y s w P c → ℕ) :
    CardResponse (C.ActualCellSites Y s w P) :=
  fun c a u =>
    (2 : ℝ) ^ Exponential.cardSize P.theta P.center (C.actualFullCard Y s w P x c a) *
      (C.actualMemberMantissa Y s w P c u *
        factor (siteOffset P.angle (P.center P.pivot) (u.val : ℕ))
          (C.actualFullCard Y s w P x c a) (V c u))

end LambertDigits.Resonance.Lattice.Linear
