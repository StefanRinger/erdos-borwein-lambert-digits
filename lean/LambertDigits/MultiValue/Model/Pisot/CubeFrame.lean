import LambertDigits.MultiValue.Model.Pisot.FrameAssembly
import LambertDigits.MultiValue.Model.Pisot.RecoveryTransport
import LambertDigits.MultiValue.Model.Pisot.AtomCap
import LambertDigits.MultiValue.Model.Pisot.AdaptiveAtoms
import LambertDigits.MultiValue.Model.Pisot.AdaptiveExpectedGain
import LambertDigits.MultiValue.Model.Pisot.FiniteTypes
import LambertDigits.MultiValue.Model.Pisot.Series
import LambertDigits.Normality.Divergence.Pisot.SpectralParameters

/-! # The complete multi-value bilateral Pisot frame

the common type, positive-share adaptive pivot,
actual two-coupling gain, full-card atoms and both M3 recovery directions
are all supplied by proved theorems. No extra interface condition remains.
-/
noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Pisot
open LambertDigits.Normality.Divergence.Pisot (commonCutRate commonCutRate_pos commonCutRate_le_log_two
  commonCutRate_le_expanding commonCutRate_le_contracting exists_admissible_grid
  stableNormBound_nonneg stableRate_pos stableRate_lt_one stableNormBound_decay)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- the genuine cube frame at every natural output
scale for every multi-value multiplicative coefficient sequence.
There is no independence or positive-mass-share premise.
-/
theorem coefficient_hasCubeFrame {rank q : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (hq : 2 ≤ q) {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℤ) (hv : v ≠ 0) :
    HasCubeFrameOnNat A β (matrixSeriesPoint A β v d.coeff) := by
  obtain ⟨D⟩ := hA.exists_spectralData
  obtain ⟨κ, c₀, hκ, hc₀, htype⟩ := pisot_matrix_values_uniform_type d hq hA
  obtain ⟨J, hJ, hgrid⟩ := exists_admissible_grid A
  let c := commonCutRate D
  have hc : 0 < c := commonCutRate_pos hA D
  have hc2 : c ≤ Real.log 2 := commonCutRate_le_log_two D
  let e := d.withGrowthPower (Real.log 2 / c) (MultiValueData.logTwo_div_cutRate_ge_one hc hc2)
  obtain ⟨p⟩ := Exponential.AdaptiveParameters.exists_windowPivot e
  let theta := p.atomTheta κ (p.realAtomBudgetConstant β κ)
  let P := p.realSelection β κ
  let ve := expandingPart A β v
  let w := D.stableProjection (intVectorCast v)
  let kernel := fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w
  let x := matrixSeriesPoint A β v d.coeff
  have hκ0 : 0 < κ := by linarith
  have hconstant : 0 < p.realAtomBudgetConstant β κ := p.realAtomBudgetConstant_pos hA.1 κ
  have hd : IsMultiValue a d.coeff := ⟨d, fun _ _ => rfl⟩
  have hfull : ∀ m, torusQuotient (bilateralFullPoint β d.coeff ve kernel m) =
      (integerTorusEndomorphism A)^[m] x :=
    fun m => (matrix_bilateralIdentity hA D v hd m).symm
  let F := multiplicativeFramework e hA ve kernel x theta P J hJ
  refine ⟨J, hJ, hgrid, F, rfl, rfl, rfl, ?_⟩
  apply frame_measurable_hypotheses e hA ve kernel x theta P
    (p.atomTheta_between_zero_one_eventually hκ0 hconstant)
    (multiplicative_gain_error_tendsto e p hA.1 hκ0 hconstant) J hJ
  · have hrec := multiplicative_framework_reconstruct_rescaled d
      (stableNormBound_nonneg D v) (stableRate_pos D) (stableRate_lt_one D) hc hc2 hA
      (commonCutRate_le_expanding D) (commonCutRate_le_contracting D)
      ve w (expandingPart_integerEquiv_eigen hA v) (stableNormBound_decay hA D v)
      x hfull theta P J hJ
    simpa only [Function.comp_def] using hrec.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  · let G := cubeExchangeGeometry A β hA.1 ve (expandingPart_ne_zero hA v hv)
      (expandingPart_eigen hA v) J hJ hgrid
    have hscales := p.actualCubeAtomScales_eventually (multiplicativePivotData e theta)
      (multiplicative_pivot_data_parameter e theta) G hA.1 hκ hc₀ htype rfl
    have hcap := eventually_multiplicative_atom_bound e G theta P hscales kernel
    filter_upwards [hcap] with Y hY
    dsimp (config := { instances := true }) only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact hY

#print axioms coefficient_hasCubeFrame
end LambertDigits.MultiValue.Model.Pisot
