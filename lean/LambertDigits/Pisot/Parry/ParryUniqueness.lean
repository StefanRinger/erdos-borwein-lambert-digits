import LambertDigits.Pisot.Parry.Assumptions
import LambertDigits.Pisot.Parry.ParryErgodicity

/-!
# The narrow classical ACIP input is proved

The proof uses the actual Parry formula, its proved invariance and ergodicity,
and Mathlib's uniqueness theorem for absolutely continuous invariant measures.
No Pisot assumption, torus statement, or external axiom is used.
-/

namespace LambertDigits.Pisot.Parry

theorem parry_unique_acip : parryUniqueACIP := by
  intro β hβ μ hμ hμac hμinv
  letI : MeasureTheory.IsProbabilityMeasure μ := hμ
  exact parryMeasure_eq_of_absolutelyContinuous hβ hμinv hμac

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.parry_unique_acip
#check LambertDigits.Pisot.Parry.parry_unique_acip
