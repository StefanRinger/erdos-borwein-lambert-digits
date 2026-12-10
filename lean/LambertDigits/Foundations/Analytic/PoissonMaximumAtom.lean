import LambertDigits.Arithmetic.Model.PoissonAtom
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

/-! the attained Poisson maximum, shared by the corresponding statement and B.48. The maximum is the actual mass at floor(mu),
using the already proved LambertDigits.Arithmetic.Model.poisson_mass_le_mode; it is not defined
as the larger practical cap 2/sqrt(mu). No new Poisson theorem is assumed.
-/

noncomputable section
open Filter LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter
open scoped Topology

namespace LambertDigits.Foundations.Analytic

/-- The literal maximum Poisson atom eta_0 of the corresponding statement/the corresponding statement, evaluated at an
existing proved mode; integer means are included.
-/
def poissonMaximumAtom (μ : ℝ) : ℝ := poissonMass μ ⌊μ⌋₊

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), every Poisson mass is bounded by the actual maximum. -/
theorem poissonMassLeMaximumAtom {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    poissonMass μ k ≤ poissonMaximumAtom μ :=
  poisson_mass_le_mode hμ k

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the stated eta_0 is an attained maximum of all masses. -/
theorem poissonMaximumAtomIsGreatest {μ : ℝ} (hμ : 0 ≤ μ) :
    IsGreatest (Set.range (poissonMass μ)) (poissonMaximumAtom μ) := by
  refine ⟨⟨⌊μ⌋₊, rfl⟩, ?_⟩
  rintro x ⟨k, rfl⟩
  exact poissonMassLeMaximumAtom hμ k

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), an equivalent supremum expression for the literal maximum. -/
theorem poissonMaximumAtomEqSup {μ : ℝ} (hμ : 0 ≤ μ) :
    poissonMaximumAtom μ = sSup (Set.range (poissonMass μ)) :=
  (poissonMaximumAtomIsGreatest hμ).csSup_eq.symm

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the actual maximum atom is strictly positive. -/
theorem poissonMaximumAtomPos {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < poissonMaximumAtom μ := by
  have hzero : 0 < poissonMass μ 0 := by
    simpa only [poissonMass, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one] using Real.exp_pos (-μ)
  exact hzero.trans_le (poissonMassLeMaximumAtom hμ 0)

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the practical cap bounds, but does not replace, eta_0. -/
theorem poissonMaximumAtomLePracticalCap {μ : ℝ} (hμ : 2 ≤ μ) :
    poissonMaximumAtom μ ≤ 2 / Real.sqrt μ :=
  poisson_mass_le_two_div_sqrt hμ ⌊μ⌋₊

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), the literal maximum tends to zero as the mean grows. -/
theorem poissonMaximumAtomTendsto {μ : ℝ → ℝ} (hμ : Tendsto μ atTop atTop) :
    Tendsto (fun Y : ℝ => poissonMaximumAtom (μ Y)) atTop (𝓝 0) := by
  have hcap : Tendsto (fun Y : ℝ => 2 / Real.sqrt (μ Y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hμ)
  apply squeeze_zero' _ _ hcap
  · filter_upwards [hμ.eventually_ge_atTop 2] with Y hY
    exact (poissonMaximumAtomPos (by linarith : 0 ≤ μ Y)).le
  · filter_upwards [hμ.eventually_ge_atTop 2] with Y hY
    exact poissonMaximumAtomLePracticalCap hY

/-- Paper: eq:arith-antipin (Equation B.40) and eq:arith-merged-antipin
(Equation B.48), enlarging a positive subunit atom cap enlarges the exact
antipinning majorant when the entropy numerator is nonnegative. -/
theorem antipinningAtomMajorantMonotone {η η' Γ : ℝ}
    (hη : 0 < η) (hηη' : η ≤ η') (hη' : η' < 1) (hΓ : 0 ≤ Γ) :
    Real.sqrt η + Γ / Real.log (1 / η) ≤
      Real.sqrt η' + Γ / Real.log (1 / η') := by
  have hη'0 : 0 < η' := hη.trans_le hηη'
  have hlog' : 0 < Real.log (1 / η') := Real.log_pos ((one_lt_div hη'0).mpr hη')
  have hlog : Real.log (1 / η') ≤ Real.log (1 / η) :=
    Real.log_le_log (one_div_pos.mpr hη'0) (one_div_le_one_div_of_le hη hηη')
  exact add_le_add (Real.sqrt_le_sqrt hηη')
    (div_le_div_of_nonneg_left hΓ hlog' hlog)

#print axioms poissonMassLeMaximumAtom
#print axioms poissonMaximumAtomIsGreatest
#print axioms poissonMaximumAtomEqSup
#print axioms poissonMaximumAtomPos
#print axioms poissonMaximumAtomLePracticalCap
#print axioms poissonMaximumAtomTendsto
#print axioms antipinningAtomMajorantMonotone
end LambertDigits.Foundations.Analytic
