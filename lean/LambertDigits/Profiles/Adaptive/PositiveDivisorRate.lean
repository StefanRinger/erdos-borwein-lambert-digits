import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityBasis.MultiplicationTable
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveDeficit
import LambertDigits.Arithmetic.Model.DivisorDensityPeriodic

/-! # The existing divisor-density remainder budget, without a profile hull -/

noncomputable section
open Filter Real Finset
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:positive (Proposition F.32), the actual finite
divisor density is the already proved octave density.
-/
theorem divisorDensityEqOctave (D : ℕ) :
    LambertDigits.Arithmetic.Model.divisorDensity D = LambertDigits.Averages.octaveDensity D := by
  have hperiod : LambertDigits.Arithmetic.Model.divisorModulus D = Nat.lcmUpto D := rfl
  have hset : (range (Nat.lcmUpto D)).filter (fun x => ∃ d ∈ Ioc (D/2) D, d ∣ x) =
      (range (Nat.lcmUpto D)).filter (fun x => ∃ d, D/2 < d ∧ d ≤ D ∧ d ∣ x) := by
    ext x
    simp only [mem_filter,mem_Ioc,and_assoc]
  simp only [LambertDigits.Arithmetic.Model.divisorDensity,LambertDigits.Averages.octaveDensity,hperiod,hset]

/-- Paper: prop:positive (Proposition F.32), the already proved
divisor-density budget including the logarithmic entropy factor.
-/
theorem divisorDensityLogBudgetTendsto :
    Tendsto (fun D : ℕ => LambertDigits.Arithmetic.Model.divisorDensity D*(1+log (log (D : ℝ))))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun D : ℕ => LambertDigits.Arithmetic.Model.divisorDensity D*log (log (D : ℝ)))
      atTop (𝓝 0) := by
    simpa only [divisorDensityEqOctave] using LambertDigits.Averages.tendsto_octaveDensity_mul_loglog
  have hzero := LambertDigits.Averages.tendsto_nonneg_of_mul_loglog
    LambertDigits.Arithmetic.Model.divisor_density_nonneg hlog
  simpa only [mul_add,mul_one,add_zero] using hzero.add hlog

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.divisorDensityLogBudgetTendsto
