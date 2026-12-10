import LambertDigits.Pisot.Transfer.Assumptions
import LambertDigits.Pisot.Transfer.PisotNonresonance
import LambertDigits.Pisot.Transfer.GeneralEigenbasis

/-! # The actual real Pisot angle, with only the named standard input -/

namespace LambertDigits.Pisot.Transfer

theorem pisot_log_ratio_finiteType
    (hBaker : standardBakerAlgebraicLogarithms)
    {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {a : ℕ} (ha : 2 ≤ a) :
    LambertDigits.Resonance.Geometry.Converse.HasFiniteType (Real.log β / Real.log (a : ℝ)) :=
  hBaker β a hβ.2.1 hβ.1 ha (irrational_pisot_log_ratio hβ hq ha)

theorem matrix_log_ratio_finiteType
    (hBaker : standardBakerAlgebraicLogarithms)
    {q : ℕ} (hq : 2 ≤ q) {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) {a : ℕ} (ha : 2 ≤ a) :
    LambertDigits.Resonance.Geometry.Converse.HasFiniteType (Real.log β / Real.log (a : ℝ)) :=
  pisot_log_ratio_finiteType hBaker hA.isPisot (by rwa [← hA.degree]) ha

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.pisot_log_ratio_finiteType
#print axioms LambertDigits.Pisot.Transfer.matrix_log_ratio_finiteType
