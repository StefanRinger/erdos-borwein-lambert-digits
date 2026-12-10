import LambertDigits.Resonance.ProfileCards
import LambertDigits.MultiValue.Model.WindowMass

/-! # Cards for a prime class of positive lower mass -/

noncomputable section
open Filter

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

/-- Only the first class needs positive relative mass in the window. -/
def PositiveCards : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → ∀ (hB : 2 ≤ 2 ^ r) (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ)))
    {κ : ℝ}, 0 < κ → κ ≤ 1 →
    (∀ᶠ Y : ℕ in atTop, κ * mu d.majorantModel Y ≤ d.classWindowMass (Y : ℝ) 0) →
      CardInputs d hB 0 (fun n => (n : ℤ))

end LambertDigits.Resonance.Lattice
