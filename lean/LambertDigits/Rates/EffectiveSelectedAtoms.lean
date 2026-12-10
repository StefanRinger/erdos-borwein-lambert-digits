import LambertDigits.Rates.EffectiveLocalAtoms
import LambertDigits.Rates.AtomClosure

/-! (Q4), at every scale passing an explicit finite list of numerical checks. -/
namespace LambertDigits.Rates.Arithmetic
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

/-- The exact full-source word atom of the actual selected protocol.
Every scale premise is a displayed finite numerical inequality; in
particular the mantissa threshold contains no choice from a limit theorem. -/
theorem selectedData_local_atom_at {a B : ℕ} (d : MStarDataDiv a) (hB : 2≤B)
    (bottom κ c₀ : ℝ) (hk : 2≤κ) (hc₀ : 0<c₀)
    (htype : ∀p:ℤ,∀q:ℕ,1≤q → c₀*(q:ℝ)^(-κ)≤|logRatio a B-(p:ℝ)/q|)
    (Y : ℕ) (hμ : 36≤mu d Y) (hH : 8≤cellH d Y)
    (hL : (L0 d bottom Y:ℝ)≤(cellH d Y:ℝ)/8)
    (hJ : (J d B Y:ℝ)≤128*(cellH d Y:ℝ)^4)
    (htarget : (1/|(d.coeff 1:ℝ)|)*((cellH d Y:ℝ)^(1/(2*κ))*(a:ℝ)^(-(cellH d Y:ℝ)))≤1)
    (hreserve : (128:ℝ)*((cellH d Y:ℝ)^(4+1/(2*κ))*(a:ℝ)^(-(1/2:ℝ)*cellH d Y))≤1)
    (hlower : 4*(a:ℝ)^(-(L0 d bottom Y:ℝ))≤log a*(1/logRatio a B+1)^(-1/(2*κ)))
    (hgapSmall : 5*(a:ℝ)^(-(cellH d Y:ℝ))<1/|(d.coeff 1:ℝ)|)
    (hwindow : logRatio a B*((LambertDigits.Rates.explicitMantissaThreshold κ c₀:ℝ)+3)≤(cellH d Y:ℝ)) :
    let theta := atomTheta d κ (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B)))
    let C := selectedData d B theta (logRatio a B) (vbar d) (L0 d bottom)
      (atomK d bottom κ) (reserveThreshold d (logRatio a B))
    ∀s:ℕ,∀w:C.Remainder Y s,∀word:JointWordAlphabet B (C.L Y) (C.D Y),∀e:C.PivotRecord Y,
      weightedEventMass (C.reference Y) {x|C.code (by omega:0<B) Y s w x=word ∧ C.pivotCounts Y s w x=e}≤
        weightedEventMass (C.reference Y) {x|C.pivotCounts Y s w x=e}*exp (-C.score Y e) := by
  let angle := logRatio a B
  let cstar := paperReserveConstant angle
  let theta := atomTheta d κ (paperAtomConstant angle κ cstar)
  let C := neutralData d B theta
  have hangle : 0<angle := logRatio_pos d.two_le_a hB
  have hcstar : 0<cstar := paperReserveConstant_pos hangle
  have hconstant : 0<paperAtomConstant angle κ cstar := paperAtomConstant_pos hangle hcstar
  have ha : 1<(a:ℝ) := by exact_mod_cast (show 1<a by have := d.two_le_a;omega)
  have hlog : log a*angle=log B := by
    dsimp only [angle,logRatio]
    field_simp [(log_pos ha).ne']
  have hparam : HasOptimizedParameters C B := neutralData_parameters d B theta
  have hchains := OptimizedAtoms.explicitAtomChain_of_optimizedParameters C hparam hB
    bottom κ c₀ cstar hk hc₀ hcstar htype (fun _=>rfl) Y hH hL hJ
    htarget hreserve hlower hgapSmall hwindow
  have hμC : 36≤C.mean Y := by
    simpa only [OptimizedAtoms.mean_eq_optimized C hparam] using hμ
  have hθ : 0<C.theta Y := div_pos
    (mul_pos hconstant (cellWidth_pos (κ:=κ) (by omega : 0<cellH d Y))) (varrho_pos d Y)
  dsimp only
  intro s w word e
  change weightedEventMass (C.reference Y)
      {x|C.code (by omega:0<B) Y s w x=word ∧
        C.actualPivotCounts Y s w angle (vbar d Y) (L0 d bottom Y) (atomK d bottom κ Y)
          (reserveThreshold d angle Y) x=e}≤
    weightedEventMass (C.reference Y)
      {x|C.actualPivotCounts Y s w angle (vbar d Y) (L0 d bottom Y) (atomK d bottom κ Y)
        (reserveThreshold d angle Y) x=e}*exp (-C.score Y e)
  exact LambertDigits.Rates.EffectiveAtoms.ModelData.actual_local_atom_of_explicit_chains C (by omega) Y s w
    angle hangle (vbar d Y) (L0 d bottom Y) (atomK d bottom κ Y)
    (reserveThreshold d angle Y) κ c₀ ha hk hc₀ htype hlog hμC hθ
    (fun x=>hchains s w (vbar d Y) x) word e

end
end LambertDigits.Rates.Arithmetic
