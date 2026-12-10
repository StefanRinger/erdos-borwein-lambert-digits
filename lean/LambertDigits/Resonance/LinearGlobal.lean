import LambertDigits.Resonance.LinearSelection
import LambertDigits.MultiValue.Model.Exponential.AdaptiveCoverage

/-! # The local occupancy bound for marked cards -/

noncomputable section
open Filter Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Averages

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))} (C : ModelData d)

def cellMean (Y : ℕ) (P : SelectionParameters 2) (c : C.ActualCell Y P) : ℝ :=
  uniformMean (fun s : Fin (C.Q Y) => ∑' z : ℕ × C.Source Y, C.coupling Y s.val z *
    (cellCount C Y s.val (C.remainder Y s.val z.1) P z.2 c : ℝ))

def CellCoverage (B : ℕ) (p : WindowPivot d) (κ : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop,
    ∀ r : C.Dilation Y, ∀ c : ↥(C.actualCellNumbers Y (p.selection B κ Y)),
    let P := p.selection B κ Y
    let K := cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c
    let E := fullCoverageModelLoss (p.angleMax B) (fullCardLocalConstant p.varianceConstant)
      (varrho d Y) (p.cellH Y) (L0 d Y)
    (P.blocks : ℝ) * (1 - E) - (1 + (P.blocks : ℝ) / P.threshold) *
        (K : ℝ) * varrho d Y * MembershipParameters.memberOutBound d A Y ≤
      cellMean C Y P (r, c)

end LambertDigits.Resonance.Lattice.Linear
