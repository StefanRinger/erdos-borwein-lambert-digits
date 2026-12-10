import LambertDigits.MultiValue.Model.Pisot.PivotRecord
import LambertDigits.MultiValue.Model.Pisot.TorusAtoms

/-! # Exact full signed reference atoms for the actual multi-value source -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.MultiValue.Model.Exponential
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Pisot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
variable {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}

/-- the real selection atom is the literal full signed
reference atom, with exact finite record and binary entropy units.
-/
theorem multiplicative_reference_cube_atom_of_scales
    (G : CubeExchangeGeometry A β v J hJ)
    (theta : ℕ → ℝ) (P : ℕ → SelectionParameters rank) (Y : ℕ) {κ c₀ : ℝ}
    (K : ActualCubeAtomScales (multiplicativePivotData d theta) G Y (P Y) κ c₀)
    (s : ℕ) (w : (multiplicativePivotData d theta).Remainder Y s)
    (hH : 0 < (P Y).H) (partition : Fin q → ℝ)
    (outerPoint : FullOutsideCounts (rank := rank)
      ((multiplicativePivotData d theta).ActualCellSites Y s w (P Y))
      (fun t => multiplicativeForwardEmbedding d Y
        ((multiplicativePivotData d theta).actualCellLocation Y s w (P Y) t)) →
        (multiplicativePivotData d theta).Dilation Y → Fin q → ℝ)
    (word : (multiplicativePivotData d theta).Dilation Y →
      Fin ((multiplicativePivotData d theta).L Y) → Fin q → Fin J)
    (record : (multiplicativePivotData d theta).PivotRecord Y) :
    let C := multiplicativePivotData d theta
    weightedEventMass (multiplicativeReference d Y).mass
      {x | actualFullCubeWords (Φ := A) (β := β) (v := v) (hgrid := hJ) C
          Y s w (P Y) hH (multiplicativeForwardEmbedding d Y) partition outerPoint x = word ∧
        multiplicativeSelectionRecord d theta P Y s w x = record} ≤
      weightedEventMass (multiplicativeReference d Y).mass
        {x | multiplicativeSelectionRecord d theta P Y s w x = record} *
          (2 : ℝ) ^ (-((multiplicativePivotData d theta).score Y record / Real.log 2)) := by
  dsimp only
  let C := multiplicativePivotData d theta
  have h := actual_full_cube_atom_of_scales C G Y s w (P Y) κ c₀ K
    (multiplicativeForwardEmbedding d Y) partition outerPoint word record
  rw [exp_neg_score_eq_two_rpow] at h
  have hmass : poissonProductWeight
      (fun tb : ↥(multiplicativeShifts d Y) × Fin rank => C.mean Y tb.2) =
      (multiplicativeReference d Y).mass := by
    change poissonProductWeight (fun tb : ↥(multiplicativeShifts d Y) × Fin rank => C.mean Y tb.2) =
      poissonProductWeight (fun tb : ↥(multiplicativeShifts d Y) × Fin rank => multiplicativeModelMass d Y tb.2)
    simp only [C, multiplicative_pivot_data_mean]
  rw [hmass] at h
  exact h

#print axioms multiplicative_reference_cube_atom_of_scales
end LambertDigits.MultiValue.Model.Pisot
