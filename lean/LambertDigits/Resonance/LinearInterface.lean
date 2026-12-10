import LambertDigits.Resonance.ProfileCards
import LambertDigits.MultiValue.Model.WindowMass
import LambertDigits.MultiValue.Model.Exponential.FullCards
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # Cards for a linear prime count in an independent base -/

noncomputable section
open Filter
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Resonance.Geometry.Converse

/-- The extra centrality test can be read from the card alone. -/
def Mark {b : Fin 2} (μ : ℝ) (L : ℕ) (q : MultiCard b) : Prop :=
  ∀ h : (0 : Fin 2) ≠ b, |(q.otherCounts ⟨0,h⟩ : ℝ) - μ| ≤ L * Real.sqrt μ

/-- Either hypothesis on the prime set supplies this lower bound on its window mass. -/
def LinearCards : Prop :=
  ∀ {B : ℕ} (hB : 2 ≤ B), MultiplicativelyIndependent 2 B →
    ∀ (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) {η : ℝ}, 0 < η →
      (∀ᶠ Y : ℕ in atTop, (lambda d.majorantModel Y) ^ η / 2 ≤ d.classWindowMass Y 0) →
        CardInputs d hB 0 (fun n => (n : ℤ))

end LambertDigits.Resonance.Lattice.Linear
