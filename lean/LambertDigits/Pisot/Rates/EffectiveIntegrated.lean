import LambertDigits.Pisot.Rates.EffectiveFrame
import LambertDigits.Pisot.Rates.RecoveryFrameAtMass
import LambertDigits.Pisot.Rates.CubeAtoms
import LambertDigits.Pisot.Rates.SignedGain

/-! # The complete explicit integrated Pisot entropy budget -/

noncomputable section
open Finset Real MeasureTheory LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Foundations.Entropy
open LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open LambertDigits.Averages.MatrixCore
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {a q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- `thm:rate-pisot`: one displayed active mass for all
five finite ingredients of the actual Pisot entropy frame.
-/
def pisotFrameMassThreshold (d : MStarDataDiv a) (padding bottom : ℝ)
    (D : StableEigenlinesDecomposition A β) (v : Fin q → ℝ) (B ρ : ℝ)
    (J : ℕ) (hJ : 0 < J) (G : CubeExchangeGeometry A β v J hJ) (κ c₀ : ℝ) : ℝ :=
  max (signedRemainderMassThreshold d padding)
    (max (frameErrorMassThreshold d padding D J)
      (max (recoveryMassThreshold d β B ρ padding v J)
        (max (cubeAtomMassThreshold d padding bottom (multiplicativeAngle a β) κ c₀
          (G.width/|(d.coeff 1 : ℝ)|) (G.gap/|(d.coeff 1 : ℝ)|))
          (signedCoverageMassThreshold d padding bottom (multiplicativeAngle a β) κ))))

/-- `thm:rate-pisot`: the complete actual integrated
entropy budget at every larger active mass. All finite source,
remainder, recovery, atom and gain estimates are proved internally.
-/
theorem integrated_pisot_entropy_of_mass (d : MStarDataDiv a) (padding bottom : ℝ)
    (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    {B ρ : ℝ} (hA : IsPisotMatrix A β) (D : StableEigenlinesDecomposition A β)
    (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hforward : 4 ≤ padding*(d.tailExponent*log β))
    (hbackward : 4 ≤ padding*(d.tailExponent*(-log ρ)))
    (v w : Fin q → ℝ) (hv : integerMatrixEquiv A hA.det_ne_zero v = β • v)
    (hdecay : ∀ j, ‖(integerMatrixEquiv A hA.det_ne_zero^j) w‖ ≤ B*ρ^j)
    (x : UnitAddTorus (Fin q))
    (hfull : ∀ m, torusQuotient
      (bilateralFullPoint β d.coeff v (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) m) =
        (integerTorusEndomorphism A)^[m] x)
    (J : ℕ) (hJ : 0 < J) (G : CubeExchangeGeometry A β v J hJ)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ r : ℕ, 1 ≤ r →
      c₀*(r : ℝ)^(-κ) ≤ |multiplicativeAngle a β-(p : ℝ)/r|)
    (hlarge : 6 ≤ (LambertDigits.Resonance.Geometry.Converse.centralPoissonConstant/(4*multiplicativeAngle a β))*bottom)
    (Y : ℕ)
    (hmass : pisotFrameMassThreshold d padding bottom D v B ρ J hJ G κ c₀ ≤ lambda d Y) :
    let S := multiplicativeNatFrameworkScale d padding bottom A β v
      (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) κ J hJ Y
    ((∑ r : ↥(dilations S.D),
      (logb 2 (spectralAlphabet D J S.ell : ℝ)/S.ell-
        LambertDigits.Rates.Parry.integratedWordEntropy (cubeThetaMeasure q J)
          (cubeFrameSymbols A J hJ x) S.ell (S.N (Y : ℝ)/(r.val : ℝ))/S.ell))/(S.M : ℝ)) ≤
      frameErrorCoefficient D J (signedGainConstant a bottom β κ)*budgetWeight (nu d Y) := by
  have htests := hmass
  simp only [pisotFrameMassThreshold, max_le_iff] at htests
  obtain ⟨hrest, hframe, hrecMass, hatomMass, hgainMass⟩ := htests
  have hκ : 0 < κ := by linarith
  apply integrated_frame_deficit_of_bounds d padding bottom hpadding hA.1 D v
    (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) x κ J hJ
    (signedGainConstant a bottom β κ) Y hrest hframe
  · exact signed_gain_nat_nonneg_of_mass d hbottom hA.1 hκ Y hgainMass
  · exact multiplicative_atom_bound_of_mass d padding bottom hpadding hbottom G
      hA.1 hk hc₀ htype (fun j => (integerMatrixEquiv A hA.det_ne_zero^j) w) Y hatomMass
  · have hh := natFrameworkScale_recovery_of_mass d bottom hpadding hA hB hρ0 hρ1
      hforward hbackward v w hv hdecay x hfull κ J hJ Y hrecMass
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  · have hh := signed_gain_mean_of_mass d hpadding hbottom hA.1 hκ hlarge Y hgainMass
    dsimp only
    change (1-signedGainConstant a bottom β κ*budgetWeight (nu d Y))*
      ((dilations (multiplicativeD d padding Y)).card : ℝ)*multiplicativeEll d padding Y*logb 2 β ≤
        multiplicativeGainMean d padding bottom β κ Y
    simpa only [LambertDigits.Rates.Pisot.Arithmetic.multiplicativeDilation, Fintype.card_coe, dilations, mul_assoc] using hh

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.integrated_pisot_entropy_of_mass
