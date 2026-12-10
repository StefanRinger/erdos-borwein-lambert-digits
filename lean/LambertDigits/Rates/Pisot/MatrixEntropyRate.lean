import LambertDigits.Rates.Pisot.Arithmetic.IntegratedEndpoint
import LambertDigits.Normality.Divergence.Pisot.SpectralParameters
import LambertDigits.Normality.Divergence.PisotBilateral
import LambertDigits.Normality.Divergence.PisotFiniteType

/-! The quantitative frame for the actual matrix series. -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot LambertDigits.Averages.MatrixCore
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The actual mean translated cube-word deficit of the matrix-series orbit. -/
def matrixIntegratedDeficit (d : MStarDataDiv a) (hA : IsPisotMatrix A β)
    (v : Fin q→ℤ) (J : ℕ) (hJ : 0<J) (Y : ℕ) : ℝ :=
  ((∑ r : ↥(dilations (LambertDigits.Rates.Arithmetic.D d Y)),
    (logb 2 (quantitativeMatrixAlphabetK hA J (LambertDigits.Rates.Arithmetic.ell d Y):ℝ)/(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)-
      LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
        (cubeFrameSymbols A J hJ (matrixSeriesPoint A β v d.coeff)) (LambertDigits.Rates.Arithmetic.ell d Y)
        ((LambertDigits.Rates.Arithmetic.N d Y:ℝ)/(r.val:ℝ))/(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)))/
    ((dilations (LambertDigits.Rates.Arithmetic.D d Y)).card:ℝ))

/-- The real-base bottom band that satisfies the exact quantitative mask condition. -/
def matrixRateBottomConstant (a : ℕ) (β : ℝ) : ℝ :=
  max 1 (24*multiplicativeAngle a β/centralPoissonConstant)

theorem matrixRateBottomConstant_pos (a : ℕ) (β : ℝ) :
    0<matrixRateBottomConstant a β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem matrixRateBottomConstant_large (d : MStarDataDiv a) (hβ : 1<β) :
    6≤(centralPoissonConstant/(4*multiplicativeAngle a β))*matrixRateBottomConstant a β := by
  have ha:=multiplicative_angle_pos d hβ
  have hc:=centralPoissonConstant_pos
  have hh:=mul_le_mul_of_nonneg_left (le_max_right (1:ℝ)
    (24*multiplicativeAngle a β/centralPoissonConstant))
    (show 0≤centralPoissonConstant/(4*multiplicativeAngle a β) by positivity)
  have he:centralPoissonConstant/(4*multiplicativeAngle a β)*
      (24*multiplicativeAngle a β/centralPoissonConstant)=6:=by field_simp <;> ring
  rwa [he] at hh

/-- Complete actual F1 for every irreducible integral Pisot matrix of degree at least two.
The spectral data, algebraic finite type, padding and bottom band are all proved internally. -/
theorem matrix_integrated_deficit_rate (d : MStarDataDiv a) (hq : 2≤q)
    (hA : IsPisotMatrix A β) (v : Fin q→ℤ) (hv : v≠0)
    (J : ℕ) (hJ : 0<J) (hgrid : admissibleGrid A J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y in atTop,
      matrixIntegratedDeficit d hA v J hJ Y≤C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  obtain ⟨D⟩:=hA.exists_spectralData
  obtain ⟨κ,c₀,hκ,hc₀,htype⟩:=pisotMatrixFiniteType hq hA d.two_le_a
  let c:=commonCutRate D
  have hc : 0<c:=commonCutRate_pos hA D
  let padding:=4/(d.tailExponent*c)
  have hp : 0<padding:=div_pos (by norm_num) (mul_pos d.tailExponent_pos hc)
  have hforward : 4≤padding*(d.tailExponent*log β):=by
    have hh:=mul_le_mul_of_nonneg_left (commonCutRate_le_expanding D) d.tailExponent_pos.le
    have hm:=mul_le_mul_of_nonneg_left hh hp.le
    have he:padding*(d.tailExponent*c)=4:=by dsimp only [padding]; field_simp [hc.ne',d.tailExponent_pos.ne']
    rw [he] at hm
    exact hm
  have hbackward : 4≤padding*(d.tailExponent*(-log (stableRate D))):=by
    have hh:=mul_le_mul_of_nonneg_left (commonCutRate_le_contracting D) d.tailExponent_pos.le
    have hm:=mul_le_mul_of_nonneg_left hh hp.le
    have he:padding*(d.tailExponent*c)=4:=by dsimp only [padding]; field_simp [hc.ne',d.tailExponent_pos.ne']
    rw [he] at hm
    exact hm
  let bottom:=matrixRateBottomConstant a β
  let ve:=expandingPart A β v
  let w:=D.stableProjection (intVectorCast v)
  let kernel:=fun j=>(integerMatrixEquiv A hA.det_ne_zero^j) w
  let x:=matrixSeriesPoint A β v d.coeff
  have hfull : ∀ m,torusQuotient (bilateralFullPoint β d.coeff ve kernel m)=
      (integerTorusEndomorphism A)^[m] x:=
    fun m=>(matrix_bilateralIdentity hA D v (show IsMStarDiv a d.coeff from ⟨d,fun _ _=>rfl⟩) m).symm
  let G:=cubeExchangeGeometry A β hA.1 ve (expandingPart_ne_zero hA v hv)
    (expandingPart_eigen hA v) J hJ hgrid
  obtain ⟨C,hC,hmain⟩:=Arithmetic.integrated_frame_rate d padding bottom hp.le
    (matrixRateBottomConstant_pos a β) hA (stableNormBound_nonneg D v)
    (stableRate_pos D) (stableRate_lt_one D) hforward hbackward ve w
    (expandingPart_integerEquiv_eigen hA v) (stableNormBound_decay hA D v)
    x hfull J hJ G hκ hc₀ htype (matrixRateBottomConstant_large d hA.1)
  refine ⟨C,hC,?_⟩
  filter_upwards [hmain] with Y hY
  simpa only [matrixIntegratedDeficit,Arithmetic.multiplicativeNatFrameworkScale,
    FrameworkScale.M,FrameworkScale.N,Arithmetic.multiplicativeD,Arithmetic.multiplicativeEll,
    LambertDigits.Rates.Arithmetic.N,Nat.cast_mul,x] using hY

end LambertDigits.Rates.Pisot
