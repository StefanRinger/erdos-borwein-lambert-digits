import LambertDigits.Correlation.Scale.MainTheoremFromHittingLaws
import LambertDigits.Correlation.Scale.HittingLaws
import LambertDigits.Certificates.E2FineClosure
import LambertDigits.Certificates.Q2Closure

namespace LambertDigits.Correlation.Scale

/-- Complete Theorem from the weak collision contract.
-/
theorem theorem_a_from_collision_from_log (hK : collisionFromLog) : theoremAStatement :=
  let h := hitting_laws_from_collision hK
  theorem_a_from_hitting_laws h.1 h.2
    LambertDigits.Certificates.erdosBorwein_zero_probability_interval LambertDigits.Certificates.qTwo_zero_probability_interval

#check @theorem_a_from_collision_from_log
#print axioms theorem_a_from_collision_from_log
end LambertDigits.Correlation.Scale
