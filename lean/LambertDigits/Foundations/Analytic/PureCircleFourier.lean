import LambertDigits.Binary.PureModel

/-! Expose the positive pure budget already internal to
pureAllLaw_eq_pureCircleMeasure, then apply the actual Fourier theorem. -/
noncomputable section
open MeasureTheory LambertDigits.Binary LambertDigits.Digits.Laws
open scoped Classical BigOperators NNReal
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-fourier (Equation 3.14), the original positive
pure-column model has a summable actual circle budget. -/
theorem purePositiveCircleBudget {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    Summable (fun i : PureIndex r =>
      (pureRate s ψ i : ℝ) * ‖(pureJump c r i : UnitAddCircle)‖) := by
  let E : Set (PureAllIndex r) := {i | 0 < i.1}
  let e := purePositiveIndexEquiv r
  let R : PureIndex r → ℝ≥0 := fun i => pureAllRate s ψ (e i).1
  have hm := pureAll_circle_budget_summable s hc hr ht ψ
  have hmE := hm.subtype (· ∈ E)
  have hmR : Summable (fun i : PureIndex r =>
      (R i : ℝ) * ‖(pureJump c r i : UnitAddCircle)‖) := by
    simpa only [Function.comp_def, e, R, pureAllJump_positive_eq] using
      hmE.comp_injective e.injective
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r (by omega))
      (Nat.gcd_pos_of_pos_right r (by omega))
  apply hmR.congr
  intro i
  rcases pureAllRate_positive_compatible s hc hq ψ i with hi | hi
  · change (pureAllRate s ψ (e i).1 : ℝ) * _ = _
    rw [hi]
  · simp [hi]

/-- Paper: eq:res-fourier (Equation 3.14), the exact positive-column
Fourier formula of the original pure circle law, for every integer k. -/
theorem pureCircleFourierFormula {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (k : ℤ) :
    circleFourier (pureCircleMeasure (r := r) s ψ) k =
      Complex.exp (∑' i : PureIndex r, (pureRate s ψ i : ℂ) *
        (phaseChar ((k : ℝ) * ((i.2.2 : ℝ) * (c : ℝ) ^ i.2.1.val /
          ((c ^ r : ℕ) : ℝ) ^ (i.1 + 1))) - 1)) := by
  rw [pureCircleMeasure_eq_poissonCircleLaw]
  exact poissonCircleLaw_fourier (pureRate s ψ) (pureJump c r)
    (purePositiveCircleBudget s hc hr ht ψ) k

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.purePositiveCircleBudget
#print axioms LambertDigits.Foundations.Analytic.pureCircleFourierFormula
