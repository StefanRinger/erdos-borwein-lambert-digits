import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenMinus
import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenTau
import LambertDigits.Foundations.Canonical.Poisson_Hits.PlusCorollary
import LambertDigits.Digits.Laws.Endpoints

/-! Both required conclusions are established without an additional residual
assumption. The scale set is inherited unchanged from the excess assumption.
-/

open Filter
open scoped Topology

namespace LambertDigits.Poisson.Hits
noncomputable section

theorem hits_minus_on_same_set
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (𝒴 : Set ℝ)
    (hEx : Tendsto LambertDigits.Sieve.Shared.excessMinus (atTop ⊓ 𝓟 𝒴) (𝓝 0)) :
    hitsMinusOn 𝒴 := by
  intro R hR θ
  exact undilation_on _ (fun m => le_of_eq (LambertDigits.Digits.Laws.norm_testMinus R θ m))
    𝒴 _ (minus_dilation_error_tendsto h26 hB hP inf_le_left hEx R (by omega) θ)

theorem hits_tau_on_same_set
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (𝒴 : Set ℝ)
    (hEx : ∀ R : ℕ, 1 ≤ R → Tendsto
      (LambertDigits.Sieve.Shared.excessTau LambertDigits.Digits.Laws.elementaryMarkDensity R)
      (atTop ⊓ 𝓟 𝒴) (𝓝 0)) :
    hitsTauOn LambertDigits.Digits.Laws.elementaryMarkDensity 𝒴 := by
  intro R hR θ
  exact undilation_on _ (fun m => le_of_eq (LambertDigits.Digits.Laws.norm_testTau R θ m))
    𝒴 _ (tau_dilation_error_tendsto h26 hB hP inf_le_left R hR (hEx R hR) θ)

/-- Required unmarked conclusion, with no additional residual assumption. -/
theorem excess_minus_imp_hit_law_minus_scales
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection) :
    LambertDigits.Sieve.Shared.hasVanishingMinusExcess → LambertDigits.Digits.Laws.hitLawMinusScales := by
  rintro ⟨𝒴, hFull, hEx⟩
  exact ⟨𝒴, hFull, hits_minus_on_same_set h26 hV hK hB hP 𝒴 hEx⟩

/-- Required marked conclusion with exactly the prescribed elementary density. -/
theorem excess_tau_imp_hit_law_tau_scales
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection) :
    LambertDigits.Sieve.Shared.hasVanishingTauExcess LambertDigits.Digits.Laws.elementaryMarkDensity →
      LambertDigits.Digits.Laws.hitLawTauScales LambertDigits.Digits.Laws.elementaryMarkDensity := by
  rintro ⟨𝒴, hFull, hEx⟩
  exact ⟨𝒴, hFull, hits_tau_on_same_set h26 hV hK hB hP 𝒴 hEx⟩

/-- Direct combination with the previously checked digit conclusion.
The excess assumption itself remains an explicit hypothesis. -/
theorem erdos_borwein_two_not_normal_from_excess
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hV : LambertDigits.Arithmetic.Model.kernelContractEmpty) (hK : LambertDigits.Arithmetic.Model.kernelContractCollision)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    (hEx : LambertDigits.Sieve.Shared.hasVanishingTauExcess LambertDigits.Digits.Laws.elementaryMarkDensity) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) :=
  LambertDigits.Digits.Laws.Endpoints.erdosBorwein_two_not_normal_from_scale_hit_law
    (excess_tau_imp_hit_law_tau_scales h26 hV hK hB hP hEx)

#print axioms erdos_borwein_two_not_normal_from_excess

#print axioms undilation_on
#print axioms hits_minus_on_same_set
#print axioms hits_tau_on_same_set
#print axioms excess_minus_imp_hit_law_minus_scales
#print axioms excess_tau_imp_hit_law_tau_scales
#print axioms excess_plus_imp_hit_law_plus_scales
#print axioms corollary331_from_excess

end
end LambertDigits.Poisson.Hits
