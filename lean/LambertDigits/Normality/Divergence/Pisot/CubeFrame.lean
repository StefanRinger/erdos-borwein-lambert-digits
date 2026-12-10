import LambertDigits.Normality.Divergence.Pisot.FrameAssembly
import LambertDigits.Normality.Divergence.Pisot.RecoveryTransport
import LambertDigits.Normality.Divergence.Pisot.AtomCap
import LambertDigits.Normality.Divergence.Pisot.SpectralParameters
import LambertDigits.Normality.Divergence.PisotBilateral

/-! The actual bilateral frame, with all arithmetic, entropy and spectral inputs proved. -/
noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Pisot
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Paper: thm:J (Theorem 7.1), the genuine cube frame on every natural
    output scale for a divergence-class coefficient sequence. The sole
    displayed finite-type input is closed algebraically in the public endpoint. -/
theorem coefficient_hasCubeFrame {a q : ℕ} (d : MStarDataDiv a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℤ) (hv : v ≠ 0)
    (htype : LambertDigits.Resonance.Geometry.Converse.HasFiniteType (Real.log β / Real.log (a : ℝ))) :
    HasCubeFrameOnNat A β (matrixSeriesPoint A β v d.coeff) := by
  obtain ⟨D⟩ := hA.exists_spectralData
  obtain ⟨κ,c₀,hκ,hc₀,htype⟩ := htype
  obtain ⟨J,hJ,hgrid⟩ := exists_admissible_grid A
  let c := commonCutRate D
  have hc : 0 < c := commonCutRate_pos hA D
  have hc2 : c ≤ Real.log 2 := commonCutRate_le_log_two D
  let e := d.withGrowthPower (Real.log 2 / c) (MStarDataDiv.logTwo_div_cutRate_ge_one hc hc2)
  let ve := expandingPart A β v
  let w := D.stableProjection (intVectorCast v)
  let kernel := fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w
  let x := matrixSeriesPoint A β v d.coeff
  have hκ0 : 0 < κ := by linarith
  have hd : IsMStarDiv a d.coeff := ⟨d,fun _ _ => rfl⟩
  have hfull : ∀ m, torusQuotient (bilateralFullPoint β d.coeff ve kernel m) =
      (integerTorusEndomorphism A)^[m] x :=
    fun m => (matrix_bilateralIdentity hA D v hd m).symm
  let F := multiplicativeFramework e hA ve kernel x κ J hJ
  refine ⟨J,hJ,hgrid,F,rfl,rfl,rfl,?_⟩
  apply frame_measurable_hypotheses e hA ve kernel x hκ0 J hJ
  · have hrec := multiplicative_framework_reconstruct_rescaled d
      (stableNormBound_nonneg D v) (stableRate_pos D) (stableRate_lt_one D) hc hc2 hA
      (commonCutRate_le_expanding D) (commonCutRate_le_contracting D)
      ve w (expandingPart_integerEquiv_eigen hA v) (stableNormBound_decay hA D v)
      x hfull κ J hJ
    simpa only [Function.comp_def] using hrec.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  · let G := cubeExchangeGeometry A β hA.1 ve (expandingPart_ne_zero hA v hv)
      (expandingPart_eigen hA v) J hJ hgrid
    have hcap := eventually_multiplicative_atom_bound e G hA.1 hκ hc₀ htype kernel
    filter_upwards [hcap] with Y hY
    dsimp (config := { instances := true }) only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact hY

#check @coefficient_hasCubeFrame
#print axioms coefficient_hasCubeFrame
end LambertDigits.Normality.Divergence.Pisot
