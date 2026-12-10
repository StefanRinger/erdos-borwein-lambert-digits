import LambertDigits.Normality.Divergence.Exponential.LocalAtoms
import LambertDigits.Normality.Divergence.Exponential.ConcreteAtomSelection

/-! Full local atoms for one actual finite remainder and the literal selected
card protocol, under only the fixed logarithmic finite-type estimate. -/

namespace LambertDigits.Normality.Divergence.Exponential

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

set_option backward.isDefEq.respectTransparency false

/-- Paper: X:atom, the complete genuine full-source local-atom theorem for the actual selected data.
-/
theorem localAtoms_selectedPaperData {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    (κ c₀ : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|) :
    (selectedPaperData d B
      (ActiveParameters.atomTheta d κ
        (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
      (logRatio a B) (ActiveParameters.vbar d) (ActiveParameters.L0 d)
      (ActiveParameters.atomK d κ)
      (ActiveParameters.reserveThreshold d (logRatio a B))).LocalAtoms (by omega : 0 < B) := by
  let angle := logRatio a B
  let cstar := paperReserveConstant angle
  let theta := ActiveParameters.atomTheta d κ (paperAtomConstant angle κ cstar)
  let C := neutralPaperData d B theta
  have hangle : 0 < angle := logRatio_pos d.two_le_a hB
  have hcstar : 0 < cstar := paperReserveConstant_pos hangle
  have hconstant : 0 < paperAtomConstant angle κ cstar := paperAtomConstant_pos hangle hcstar
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hlog : Real.log a * angle = Real.log B := by
    dsimp only [angle, logRatio]
    field_simp [(Real.log_pos ha).ne']
  have hparam : C.PaperParameters B :=
    paperData_parameters d B theta (zeroPaperSelection d B theta)
  have hchains := C.actualAtomChain_of_paperParameters hparam
    hB κ c₀ cstar hk hc₀ hcstar htype (fun _ => rfl)
  have hμ : ∀ᶠ Y in atTop, 36 ≤ C.mean Y :=
    (C.mean_tendsto_of_paperParameters hparam).eventually_ge_atTop 36
  have hθ : ∀ᶠ Y in atTop, 0 < theta Y := by
    filter_upwards [(ActiveParameters.cellH_tendsto d).eventually_gt_atTop 0] with Y hH
    exact ActiveParameters.atomTheta_pos d κ hconstant hH
  apply selectedPaperData_localAtoms_of_chains d (by omega : 0 < B) theta angle hangle
    (ActiveParameters.vbar d) (ActiveParameters.L0 d) (ActiveParameters.atomK d κ)
    (ActiveParameters.reserveThreshold d angle) κ c₀ ha hk hc₀ htype hlog hμ hθ
  filter_upwards [hchains] with Y hchainsY
  intro s hs w x₀
  exact hchainsY s w (ActiveParameters.vbar d Y) x₀

#print axioms localAtoms_selectedPaperData

end
end LambertDigits.Normality.Divergence.Exponential
