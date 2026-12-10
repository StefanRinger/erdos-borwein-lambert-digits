import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.LocalAtoms
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteAtomSelection
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.VarianceScales

/-!
# Complete local atom conclusion for the paper's literal parameters

The actual chain of maps has been constructed, its raw-fiber atom bound
established, and the raw transcript fully marginalized. The only substantive
hypothesis remaining here is the explicitly named finite type of the fixed
logarithmic base relation.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

set_option backward.isDefEq.respectTransparency false

/-- Full local-atom theorem for the same actual finite remainder and
literal selected-card protocol, without a chain or atom hypothesis. -/
theorem local_atoms_selected_paper_data {a B : ℕ} (d : MStarData a) (hB : 2 ≤ B)
    (κ c₀ : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|) :
    (selectedPaperData d B
      (ExponentialParameters.atomTheta d κ
        (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
      (logRatio a B) (ExponentialParameters.vbar d) ExponentialParameters.L0
      (ExponentialParameters.atomK d κ)
      (ExponentialParameters.reserveThreshold d (logRatio a B))).localAtoms (by omega : 0 < B) := by
  let angle := logRatio a B
  let cstar := paperReserveConstant angle
  let theta := ExponentialParameters.atomTheta d κ (paperAtomConstant angle κ cstar)
  let C := neutralPaperData d B theta
  have hangle : 0 < angle := logRatio_pos d.two_le_a hB
  have hcstar : 0 < cstar := paperReserveConstant_pos hangle
  have hconstant : 0 < paperAtomConstant angle κ cstar := paperAtomConstant_pos hangle hcstar
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have hlog : Real.log a * angle = Real.log B := by
    dsimp only [angle, logRatio]
    field_simp [(Real.log_pos ha).ne']
  have hparam : C.PaperParameter (chosenTailExponent d) B :=
    paperData_parameters d B theta (zeroPaperSelection d B theta)
  have hchains := C.actualAtomChain_of_paperParameters hparam
    (chosenTailExponent_valid d).1 hB κ c₀ cstar hk hc₀ hcstar htype (fun _ => rfl)
  have hμ : ∀ᶠ Y in atTop, 36 ≤ C.mean Y :=
    (C.mean_tendsto_of_paperParameters hparam).eventually_ge_atTop 36
  have hθ : ∀ᶠ Y in atTop, 0 < theta Y := by
    filter_upwards [(ExponentialParameters.cellH_tendsto d).eventually_gt_atTop 0] with Y hH
    exact ExponentialParameters.atomTheta_pos d κ hconstant hH
  apply selectedPaperData_localAtoms_of_chains d (by omega : 0 < B) theta angle hangle
    (ExponentialParameters.vbar d) ExponentialParameters.L0 (ExponentialParameters.atomK d κ)
    (ExponentialParameters.reserveThreshold d angle) κ c₀ ha hk hc₀ htype hlog hμ hθ
  filter_upwards [hchains] with Y hchainsY
  intro s hs w x₀
  exact hchainsY s w (ExponentialParameters.vbar d Y) x₀

#print axioms local_atoms_selected_paper_data

end
end LambertDigits.Resonance.Geometry.Converse
