
import LambertDigits.Applications.Extensions.CarryPhaseDensities

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions
open LambertDigits.Binary
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the two full source
phase masses form a probability law. -/
theorem d4ParityMassTotal : d4ParityMass 0 + d4ParityMass 1 = 1 := by
  rw [d4ParityMassEqTypePredicate, d4ParityMassEqTypePredicate]
  have he : (fun T : LocalType => ¬d4TypePhase T = (0 : ℤ) % 2) =
      (fun T : LocalType => d4TypePhase T = (1 : ℤ) % 2) := by
    funext T
    apply propext
    dsimp [d4TypePhase]
    omega
  have hh := typePredicateDensity_add_not d4Data (q := 2) (by norm_num)
    (fun T => d4TypePhase T = (0 : ℤ) % 2)
  rw [he] at hh
  exact hh

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact retained-prime and
valuation-cutoff residue mass, still attached to the original source phase. -/
def d4CappedParityMass (a P k : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
    (fun n => d4TypePhase (cappedSourceType d4Data 2 P k n) = (a : ℤ) % 2)
    (typeModulus 2 P k)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), both cutoffs are removed
with the already proved actual square and high-power exceptional counts. -/
theorem d4ParityMassCappedError (a P k : ℕ) :
    |d4ParityMass a - d4CappedParityMass a P k| ≤ badTypeError P k := by
  rw [d4ParityMassEqTypePredicate]
  have hactual := typePredicateProportion_tendsto d4Data (q := 2) (by norm_num)
    (fun T => d4TypePhase T = (a : ℤ) % 2)
  have hcapped := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
    (fun n => d4TypePhase (cappedSourceType d4Data 2 P k n) = (a : ℤ) % 2)
    (typeModulus_pos (by norm_num : 0 < 2) P k)
    (fun n => by rw [cappedSourceType_periodic])
  apply le_of_tendsto ((hactual.sub hcapped).abs)
  exact Eventually.of_forall (fun N =>
    typePredicateProportion_capped_error d4Data 2 P k
      (fun T => d4TypePhase T = (a : ℤ) % 2) N
      (by simp [d4Data, generalDataOfM]))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual finite
parity mean whose CRT/Euler evaluation is the next proof obligation. -/
def d4CappedParityDifference (P k : ℕ) : ℝ :=
  d4CappedParityMass 0 P k - d4CappedParityMass 1 P k

/-- Paper: prop:carry-phase-d4 (Proposition D.2), explicit error between
the full arithmetic parity mass and the finite residue calculation. -/
theorem d4CappedParityDifferenceError (P k : ℕ) :
    |d4ParityMass 0 - d4ParityMass 1 - d4CappedParityDifference P k| ≤
      2 * badTypeError P k := by
  have h0 := abs_le.mp (d4ParityMassCappedError 0 P k)
  have h1 := abs_le.mp (d4ParityMassCappedError 1 P k)
  unfold d4CappedParityDifference
  apply abs_le.mpr
  constructor <;> linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact convergence of
the finite arithmetic parity means to the full mass difference. -/
theorem d4CappedParityDifferenceTendsto :
    Tendsto (fun P : ℕ => d4CappedParityDifference P (2 * P)) atTop
      (𝓝 (d4ParityMass 0 - d4ParityMass 1)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz : Tendsto (fun P : ℕ => 2 * badTypeError P (2 * P)) atTop (𝓝 0) := by
    simpa using badTypeError_diagonal_tendsto_zero.const_mul 2
  apply squeeze_zero (fun P => dist_nonneg) _ hz
  intro P
  rw [Real.dist_eq, abs_sub_comm]
  exact d4CappedParityDifferenceError P (2 * P)

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.d4ParityMassTotal
#print axioms LambertDigits.Applications.Extensions.d4ParityMassCappedError
#print axioms LambertDigits.Applications.Extensions.d4CappedParityDifferenceError
#print axioms LambertDigits.Applications.Extensions.d4CappedParityDifferenceTendsto
