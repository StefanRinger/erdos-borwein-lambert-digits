import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenPlus
import LambertDigits.Foundations.Canonical.Poisson_Hits.Undilation

/-! # The optional plus conclusion on exactly the same set of scales -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Poisson.Hits

theorem hits_plus_on_same_set
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (scales : Set ℝ)
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessPlus (atTop ⊓ 𝓟 scales) (𝓝 0)) :
    hitsPlusOn scales := by
  intro R hR theta
  exact undilation_on _ (fun m => (norm_testPlus R theta m).le)
    scales _ (plus_dilation_error_tendsto h26 hB hP inf_le_left hEx R hR theta)

theorem excess_plus_imp_hit_law_plus_scales
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection) :
    LambertDigits.Sieve.Shared.hasVanishingPlusExcess → hitLawPlusScales := by
  rintro ⟨scales, hFull, hEx⟩
  exact ⟨scales, hFull, hits_plus_on_same_set h26 hV hK hB hP scales hEx⟩

#print axioms hits_plus_on_same_set
#print axioms excess_plus_imp_hit_law_plus_scales

end LambertDigits.Poisson.Hits
