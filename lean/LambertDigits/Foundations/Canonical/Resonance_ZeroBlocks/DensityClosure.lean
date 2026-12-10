import LambertDigits.Resonance.ZeroBlocks.Assumptions
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityFormula
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-!
# Closing the coefficient and support-density contracts

These are proof terms for the named propositions. They are
ordinary theorems with no additional mathematical arguments.
-/

namespace LambertDigits.Resonance.ZeroBlocks

theorem support_density_formula : supportDensityFormula := by
  intro a g hg
  refine ⟨supportProportion_tendsto_of_isMStar hg, supportDensity_pos hg, ?_⟩
  intro d hd
  exact supportDensity_eq_euler d hd

theorem lambert_data : lambertData := by
  refine ⟨tauCoefficients_isMStar, ?_⟩
  intro B hB
  exact seriesValue_tau_eq_erdosBorwein hB

#print axioms support_density_formula
#print axioms lambert_data

end LambertDigits.Resonance.ZeroBlocks
