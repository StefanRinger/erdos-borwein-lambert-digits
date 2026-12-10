import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityBasis.MultiplicationTable
import LambertDigits.Arithmetic.Model.DivisorDensityIdentification
import LambertDigits.Arithmetic.Model.DivisorDensityRate
import LambertDigits.Arithmetic.Model.Assumptions

/-! # Lemma without any remaining arithmetic input

No core contracts or model assumptions are used.
-/

namespace LambertDigits.Arithmetic.Model

/-- Lemma A.5 (`lem:erdos`), established entirely from the elementary basis. -/
theorem divisor_density_lemma_a5 : divisorDensityLemmaA5 := by
  obtain ⟨C, hC, hmajor⟩ := rankinDensityMajorant_le_log_rpow
  refine ⟨C, hC, ?_⟩
  intro D hD
  rw [divisor_density_eq_octave_density]
  exact (LambertDigits.Averages.Ordinary.octaveDensity_le_rankinDensityMajorant
    ((by decide : 2 ≤ 3).trans hD)).trans (hmajor D hD)

#print axioms LambertDigits.Averages.Ordinary.sum_omegaWeight_le_exp
#print axioms LambertDigits.Averages.Ordinary.uniformMean_octaveHit
#print axioms LambertDigits.Averages.Ordinary.octaveDensity_le_rankinDensityMajorant
#print axioms divisor_density_lemma_a5

end LambertDigits.Arithmetic.Model
