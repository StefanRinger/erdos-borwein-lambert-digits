import LambertDigits.Probability.Coupling.Data
import LambertDigits.Arithmetic.Model.Assumptions
import LambertDigits.Probability.Endpoints

/-!
# The finite kernel contracts are theorems

The original void and collision kernel contracts are retained verbatim.
Only the data transported field by field are passed to the established
S_V and S_K theorems.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Probability.Coupling

/-- The complete LambertDigits.Arithmetic.Model void contract follows from S_V without a named assumption.
-/
theorem core_empty_contract : LambertDigits.Arithmetic.Model.kernelContractEmpty := by
  intro S inst J k F I c mStar m G hJ eta heta hsmall hq B hB halpha
  have hq' : (toCore F).smallReference eta := hq
  have halpha' : 1 / 2 ≤ (toCore F).alphaV I c B
      ((toCore F).s2Star I mStar eta) := by
    simpa only [to_core_alphaV] using halpha
  have h := LambertDigits.Probability.S_V (toCore F) (geometry_to_core G) hJ
    heta hsmall hq' hB halpha'
  simpa only [to_core_kappaV, to_core_alphaV, binary_entropy_eq, to_core_empty]
    using h

/-- The complete LambertDigits.Arithmetic.Model collision contract follows from S_K without a named assumption.
-/
theorem core_collision_contract : LambertDigits.Arithmetic.Model.kernelContractCollision := by
  intro S inst J k F I c mStar m G hJ eta heta hsmall hq L lam hlam A hA
  have hq' : (toCore F).smallReference eta := hq
  have h := LambertDigits.Probability.S_K (toCore F) (geometry_to_core G) hJ
    heta hsmall hq' lam (fun s a => (hlam s a).1) (fun s a => (hlam s a).2) hA
  simpa only [to_core_Flambda, to_core_Qlambda, to_core_S2_star,
    to_core_Kbar, to_core_P2] using h

#print axioms core_empty_contract
#print axioms core_collision_contract

end LambertDigits.Probability.Coupling
