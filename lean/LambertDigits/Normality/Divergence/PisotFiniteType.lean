import LambertDigits.Pisot.Transfer.PisotNonresonance
import LambertDigits.Pisot.Transfer.GeneralEigenbasis
import LambertDigits.Resonance.Natural.BakerFiniteType

/-! # The finite type of the expanding logarithmic ratio -/

noncomputable section

namespace LambertDigits.Normality.Divergence

/-- Paper: X:type. The noninteger Pisot logarithmic
ratio has finite irrational type, using the existing proved Baker bound.
-/
theorem pisotFiniteType {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β) {a : ℕ} (ha : 2 ≤ a) :
    LambertDigits.Resonance.Geometry.Converse.HasFiniteType (Real.log β / Real.log (a : ℝ)) := by
  have hirr := LambertDigits.Pisot.Transfer.irrational_pisot_log_ratio hβ hq ha
  exact LambertDigits.Transcendence.LinearForms.log_ratio_finiteType_of_linearForm_lower_bound hβ.1 ha
    (LambertDigits.Resonance.Natural.algebraicLinearFormBound β a hβ.2.1 hβ.1 ha hirr)

/-- Paper: thm:J (Theorem 7.1). The finite type needed by an arbitrary
irreducible integral Pisot matrix of degree at least two. -/
theorem pisotMatrixFiniteType {q : ℕ} (hq : 2 ≤ q)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) {a : ℕ} (ha : 2 ≤ a) :
    LambertDigits.Resonance.Geometry.Converse.HasFiniteType (Real.log β / Real.log (a : ℝ)) := by
  apply pisotFiniteType hA.isPisot
  · rwa [← hA.degree]
  · exact ha

#check @pisotFiniteType
#check @pisotMatrixFiniteType
#print axioms pisotFiniteType
#print axioms pisotMatrixFiniteType

end LambertDigits.Normality.Divergence
