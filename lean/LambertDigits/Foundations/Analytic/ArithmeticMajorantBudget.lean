import LambertDigits.Foundations.Analytic.PoissonMaximumAtom

/-!
# Normalizing the exact arithmetic antipinning majorant
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:arith-antipin (Equation B.40), normalization of the exact
maximum-atom majorant by the actual entropy density. -/
theorem arithmeticMajorantLeBudget {η η' m K I J budget : ℝ}
    (hη : 0 < η) (hηη' : η ≤ η') (hη' : η' < 1)
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hJ : 0 < J) (hJI : J ≤ I)
    (hbudget : K / J ≤ budget) :
    Real.sqrt η + 3 * m * K / (I * Real.log (1 / η)) ≤
      Real.sqrt η' + 3 * m * budget / Real.log (1 / η') := by
  have hI : 0 < I := hJ.trans_le hJI
  have hlog' : 0 < Real.log (1 / η') :=
    Real.log_pos ((one_lt_div (hη.trans_le hηη')).mpr hη')
  have hKI : K / I ≤ budget :=
    (div_le_div_of_nonneg_left hK hJ hJI).trans hbudget
  have hmono := antipinningAtomMajorantMonotone hη hηη' hη'
    (by positivity : 0 ≤ 3 * m * (K / I))
  calc
    _ = Real.sqrt η + (3 * m * (K / I)) / Real.log (1 / η) := by ring
    _ ≤ Real.sqrt η' + (3 * m * (K / I)) / Real.log (1 / η') := hmono
    _ ≤ Real.sqrt η' + 3 * m * budget / Real.log (1 / η') := by
      gcongr

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.arithmeticMajorantLeBudget
