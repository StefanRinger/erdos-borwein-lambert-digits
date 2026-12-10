import LambertDigits.Rates.Pisot.Arithmetic.IntegratedSelectionRate
import LambertDigits.Rates.Pisot.Arithmetic.ExpectedGain

/-! Every Q1--Q5 input is proved on the actual source. -/
noncomputable section
open Finset Filter Real MeasureTheory LambertDigits.Resonance.ZeroBlocks LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Normality.Divergence (MStarDataDiv)
open LambertDigits.Averages.MatrixCore LambertDigits.Normality.Divergence.Pisot
open scoped Classical Topology BigOperators
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a q : ℕ}

/-- The actual quantitative integrated frame, with no remaining arithmetic or entropy input. -/
theorem integrated_frame_rate (d : MStarDataDiv a) (padding bottom : ℝ)
    (hpadding : 0≤padding) (hbottom : 0<bottom)
    {A : Matrix (Fin q) (Fin q) ℤ} {β B ρ : ℝ} (hA : IsPisotMatrix A β)
    (hB : 0≤B) (hρ0 : 0<ρ) (hρ1 : ρ<1)
    (hforward : 4≤padding*(d.tailExponent*log β))
    (hbackward : 4≤padding*(d.tailExponent*(-log ρ)))
    (v w : Fin q→ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v=β • v)
    (hdecay : ∀ j,‖(integerMatrixEquiv A hA.det_ne_zero^j) w‖≤B*ρ^j)
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m,torusQuotient
      (bilateralFullPoint β d.coeff v (fun j=>(integerMatrixEquiv A hA.det_ne_zero^j) w) m)=
        (integerTorusEndomorphism A)^[m] x)
    (J : ℕ) (hJ : 0<J) (G : CubeExchangeGeometry A β v J hJ)
    {κ c₀ : ℝ} (hk : 2≤κ) (hc₀ : 0<c₀)
    (htype : ∀ p : ℤ,∀ r : ℕ,1≤r→
      c₀*(r:ℝ)^(-κ)≤|multiplicativeAngle a β-(p:ℝ)/r|)
    (hlarge : 6≤(LambertDigits.Resonance.Geometry.Converse.centralPoissonConstant/(4*multiplicativeAngle a β))*bottom) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y in atTop,
      let S:=multiplicativeNatFrameworkScale d padding bottom A β v
        (fun j=>(integerMatrixEquiv A hA.det_ne_zero^j) w) κ J hJ Y
      ((∑ r : ↥(dilations S.D),
        (logb 2 (quantitativeMatrixAlphabetK hA J S.ell:ℝ)/S.ell-
          LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
            (cubeFrameSymbols A J hJ x) S.ell (S.N (Y:ℝ)/(r.val:ℝ))/S.ell))/(S.M:ℝ))≤
        C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y) := by
  obtain ⟨CG,hCG,hgain⟩:=exists_multiplicative_gain_mean_rate d padding bottom hpadding hbottom hA.1
    (by linarith : 0<κ) hlarge
  apply integrated_frame_rate_of_actual_gain d padding bottom hpadding hbottom hA hB hρ0 hρ1
    hforward hbackward v w hv hdecay x hfull J hJ G hk hc₀ htype hCG
  filter_upwards [hgain] with Y hg
  dsimp only
  change (1-CG*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))*
    ((dilations (multiplicativeD d padding Y)).card:ℝ)*multiplicativeEll d padding Y*logb 2 β≤
      multiplicativeGainMean d padding bottom β κ Y
  simpa only [multiplicativeDilation,Fintype.card_coe,dilations,mul_assoc] using hg

end LambertDigits.Rates.Pisot.Arithmetic
