import LambertDigits.Pisot.Transfer.MultiplicativeFrameworkAssembly
import LambertDigits.Pisot.Transfer.MultiplicativeReconstruction
import LambertDigits.Pisot.Transfer.MultiplicativeAtomCap
import LambertDigits.Pisot.Transfer.MultiplicativeSpectralParameter
import LambertDigits.Pisot.Transfer.GeneralM1
import LambertDigits.Pisot.Transfer.PisotDiophantine
import LambertDigits.Pisot.Transfer.SeriesIdentification
import LambertDigits.Pisot.Transfer.PisotFrameworkParameter

/-! # The complete actual bilateral frame of Theorem
-/

noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Resonance.ZeroBlocks LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- All new frame work, under the ordinary finite-type input for the
actual real angle. Every model, remainder, record and gain is concrete. -/
theorem multiplicative_coeff_hasCubeFrameOnNat {a q : ℕ} (d : MStarData a)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℤ) (hv : v ≠ 0)
    (htype : LambertDigits.Resonance.Geometry.Converse.HasFiniteType (Real.log β / Real.log (a : ℝ))) :
    HasCubeFrameOnNat A β (matrixSeriesPoint A β v d.coeff) := by
  obtain ⟨D⟩ := hA.exists_spectralData
  obtain ⟨κ,c₀,hκ,hc₀,htype⟩ := htype
  obtain ⟨J,hJ,hgrid⟩ := exists_admissibleGrid A
  let η := multiplicativeTailExponent d
  let c := matrixCutRate D
  let ve := expandingPart A β v
  let w := D.stableProjection (intVectorCast v)
  let kernel := fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j) w
  let x := matrixSeriesPoint A β v d.coeff
  have hη : 0 < η := (multiplicativeTailExponent_spec d).1
  have hη1 : η ≤ 1 := (multiplicativeTailExponent_spec d).2.1
  have hc : 0 < c := matrixCutRate_pos hA D
  have hκ0 : 0 < κ := by linarith
  have hd : IsMStar a d.coeff := ⟨d,fun _ _ => rfl⟩
  have hprefix : ∀ X : ℕ, 0 < X →
      (∑ n ∈ Ioc 0 X, |(d.coeff n : ℝ)| ^ η) ≤
        multiplicativeMomentConstant d * X * (1 + Real.log X) :=
    fun X hX => mstar_fractional_prefix_le d (fun _ _ => rfl) hX
  have hfull : ∀ m, torusQuotient (bilateralFullPoint β d.coeff ve kernel m) =
      (integerTorusEndomorphism A)^[m] x :=
    fun m => (matrix_bilateral_identity_mstar hA D v hd m).symm
  let F := multiplicativeFramework d η c hA ve kernel x κ J hJ
  refine ⟨J,hJ,hgrid,F,rfl,rfl,rfl,?_⟩
  apply multiplicative_framework_assembly d hη hc hA ve kernel x hκ0 J hJ
  · have hrec := multiplicative_framework_reconstruct d hη hη1 hc
      (multiplicativeMomentConstant_pos d).le (matrixStableBound_nonneg D v)
      D.rho_pos D.rho_lt_one hA (matrixCutRate_le_expanding D)
      (matrixCutRate_le_contracting D) ve w (expandingPart_integerEquiv_eigen hA v)
      (matrixStableBound_decay hA D v) hprefix x hfull κ J hJ
    simpa only [Function.comp_def] using hrec.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  · let G := cubeExchangeGeometry A β hA.1 ve (expandingPart_ne_zero hA v hv)
      (expandingPart_eigen hA v) J hJ hgrid
    have hcap := eventually_multiplicative_atom_bound d G hη hc hA.1 hκ hc₀ htype kernel
    filter_upwards [hcap] with Y hY
    dsimp (config := { instances := true }) only [multiplicativeFramework]
    rw [multiplicative_framework_scale_nat_cast]
    exact hY

/-- The actual MStar point, with the separately named algebraic-logarithm
standard theorem as its only external input. No Haar or entropy hypothesis. -/
theorem multiplicative_hasCubeFrameOnNat
    (hBaker : standardBakerAlgebraicLogarithms)
    {q : ℕ} (hq : 2 ≤ q) {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0)
    {a : ℕ} {u : ℕ → ℤ} (hu : IsMStar a u) :
    HasCubeFrameOnNat A β (matrixSeriesPoint A β v u) := by
  obtain ⟨d,hdu⟩ := hu
  rw [matrixSeriesPoint_congr_positive A β v hdu]
  exact multiplicative_coeff_hasCubeFrameOnNat d hA v hv
    (matrix_log_ratio_finiteType hBaker hq hA d.two_le_a)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.multiplicative_coeff_hasCubeFrameOnNat
#print axioms LambertDigits.Pisot.Transfer.multiplicative_hasCubeFrameOnNat
