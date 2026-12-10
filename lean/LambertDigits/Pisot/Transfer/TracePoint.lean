import LambertDigits.Pisot.Transfer.CompanionMatrix

/-! # Exact identification of the companion trace point and its full orbit -/

namespace LambertDigits.Pisot.Transfer

theorem matrixSeriesPoint_companion_trace {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (u : ℕ → ℤ) :
    matrixSeriesPoint (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β
      (LambertDigits.Pisot.Geometry.pisotTraceVector hβ) u = powerPoint β (LambertDigits.Pisot.Geometry.betaSeries β u) := by
  calc
    _ = LambertDigits.Pisot.Geometry.torusQuotient (LambertDigits.Pisot.Geometry.betaSeries β u •
        LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) :=
      congrArg (fun e : Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → ℝ =>
        LambertDigits.Pisot.Geometry.torusQuotient (LambertDigits.Pisot.Geometry.betaSeries β u • e))
          (expandingPart_companion_trace hβ)
    _ = _ := by
      funext i
      change ((LambertDigits.Pisot.Geometry.betaSeries β u * β ^ i.val : ℝ) : UnitAddCircle) = _
      exact congrArg (fun y : ℝ => (y : UnitAddCircle)) (mul_comm _ _)

theorem matrixOrbit_companion_trace {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (u : ℕ → ℤ) :
    matrixOrbit (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β))
      (matrixSeriesPoint (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β
        (LambertDigits.Pisot.Geometry.pisotTraceVector hβ) u) =
      LambertDigits.Pisot.Geometry.torusPowerOrbit β (LambertDigits.Pisot.Geometry.betaSeries β u) (LambertDigits.Pisot.Geometry.pisotDegree β) := by
  rw [matrixSeriesPoint_companion_trace hβ u]
  exact matrixOrbit_powerPoint hβ.2.1 _

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.matrixSeriesPoint_companion_trace
#print axioms LambertDigits.Pisot.Transfer.matrixOrbit_companion_trace
