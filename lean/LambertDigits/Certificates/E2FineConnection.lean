import LambertDigits.Certificates.E2CarryRemainder
import LambertDigits.Certificates.E2MarksLowerMass
import LambertDigits.Certificates.E2RationalMasses

/-!
# The sharp analytic conclusion for a finite E(2) certificate

All numerical hypotheses below concern explicit rational lower weights
and finite coefficients. The actual circle probability is reached only
through the established measure adapters and the carry remainder.
-/

open MeasureTheory ProbabilityTheory

namespace LambertDigits.Certificates

noncomputable section

def expNegTwoLower : ℚ := expNegOneLower ^ 2
def expNegTwoUpper : ℚ := expNegOneUpper ^ 2

theorem expNegTwoLower_le : (expNegTwoLower : ℝ) ≤ Real.exp (-2) := by
  have hL0 : (0 : ℝ) ≤ (expNegOneLower : ℝ) := by exact_mod_cast expNegOneLower_pos.le
  have h := pow_le_pow_left₀ hL0 expNegOneLower_le 2
  have heq : (Real.exp (-1)) ^ 2 = Real.exp (-2) := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  simpa only [expNegTwoLower, Rat.cast_pow, heq] using h

theorem exp_neg_two_le_expNegTwoUpper : Real.exp (-2) ≤ (expNegTwoUpper : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le_upper 2
  have heq : (Real.exp (-1)) ^ 2 = Real.exp (-2) := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  simpa only [expNegTwoUpper, Rat.cast_pow, heq] using h

/-- Retained rational prime weights, with the proved large-prime survival factor,
give actual marked Poisson column lower bounds. -/
theorem erdosBorwein_column_mass_lower_of_mark_certificate
    (K H C M : ℕ) (hK : 1 ≤ K) (hH : 2 ≤ H)
    (wMark wColumn : Fin (C + 1) → ℚ)
    (hMark0 : ∀ u, 0 ≤ wMark u)
    (hMark : ∀ u, wMark u ≤
      (1 - 1 / (K : ℚ)) * e2LowerMarkMass K.primesLE H u.val)
    (hColumn : ∀ u, wColumn u ≤
      e2FinitePoissonCoefficient C M expNegOneLower wMark u.val) (u : Fin (C + 1)) :
    (wColumn u : ℝ) ≤
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real {u.val} := by
  let ν := LambertDigits.Digits.Laws.integerMarkLaw LambertDigits.Digits.Laws.elementaryMarkDensity
    LambertDigits.Digits.Laws.elementaryMarkDensity_spec
  have hMarkMass (s : Fin (C + 1)) : (wMark s : ℝ) ≤ ν.real {s.val} := by
    have hr : (wMark s : ℝ) ≤
        (1 - 1 / (K : ℝ)) * (e2LowerMarkMass K.primesLE H s.val : ℝ) := by
      simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        using (Rat.cast_mono (K := ℝ) (hMark s))
    exact hr.trans (e2LowerMarkMass_le_actualMarkLaw
      LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec K H s.val hK hH)
  have hc : (wColumn u : ℝ) ≤
      (e2FinitePoissonCoefficient C M expNegOneLower wMark u.val : ℝ) := by
    exact_mod_cast hColumn u
  exact hc.trans (e2FinitePoissonCoefficient_le_mass ν C M u.val expNegOneLower wMark
    hMark0 hMarkMass expNegOneLower_le)

/-- The only final arithmetic comparisons needed from positive even/odd carry lower bounds. -/
theorem erdosBorwein_interval_of_carry_bounds
    (E O L U : ℚ) (hEhalf : (1 / 2 : ℚ) ≤ E)
    (hE : (E : ℝ) ≤ prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56)
    (hO : (O : ℝ) ≤ 1 - prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56)
    (hL : L + 16 / (10 : ℚ) ^ 9 ≤ 1 / 2 + expNegTwoLower * (E - 1 / 2))
    (hU : 1 / 2 + expNegTwoUpper * (1 / 2 - O) + 16 / (10 : ℚ) ^ 9 ≤ U) :
    (L : ℝ) ≤ pZeroErdosBorwein ∧ pZeroErdosBorwein ≤ (U : ℝ) := by
  let c := prefixCarryEvenProbability
    (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
      LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56
  have hhalf : (1 / 2 : ℝ) ≤ E := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (Rat.cast_mono (K := ℝ) hEhalf)
  have hc0 : 0 ≤ c - 1 / 2 := by dsimp [c]; linarith only [hhalf, hE]
  have hE0 : 0 ≤ (E : ℝ) - 1 / 2 := by linarith only [hhalf]
  have hupper0 : (0 : ℝ) ≤ (expNegTwoUpper : ℝ) := by
    exact (Real.exp_pos (-2)).le.trans exp_neg_two_le_expNegTwoUpper
  have hlowprod : (expNegTwoLower : ℝ) * ((E : ℝ) - 1 / 2) ≤
      Real.exp (-2) * (c - 1 / 2) :=
    mul_le_mul expNegTwoLower_le (by dsimp [c]; linarith only [hE]) hE0
      (Real.exp_pos (-2)).le
  have hupprod : Real.exp (-2) * (c - 1 / 2) ≤
      (expNegTwoUpper : ℝ) * (1 / 2 - (O : ℝ)) :=
    mul_le_mul exp_neg_two_le_expNegTwoUpper
      (by dsimp [c]; linarith only [hO]) hc0 hupper0
  have hL' : (L : ℝ) + 16 / (10 : ℝ) ^ 9 ≤
      1 / 2 + (expNegTwoLower : ℝ) * ((E : ℝ) - 1 / 2) := by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_mono (K := ℝ) hL)
  have hU' : 1 / 2 + (expNegTwoUpper : ℝ) * (1 / 2 - (O : ℝ)) +
      16 / (10 : ℝ) ^ 9 ≤ (U : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_mono (K := ℝ) hU)
  have hrest := abs_lt.mp erdosBorwein_zero_probability_carry_56_error_sharp
  change -(16 / (10 : ℝ) ^ 9) <
      pZeroErdosBorwein - (1 / 2 + Real.exp (-2) * (c - 1 / 2)) ∧
      pZeroErdosBorwein - (1 / 2 + Real.exp (-2) * (c - 1 / 2)) <
        16 / (10 : ℝ) ^ 9 at hrest
  constructor <;> linarith only [hL', hU', hlowprod, hupprod, hrest.1, hrest.2]

/-- Full finite-coefficient interface, ready for kernel-checked even/odd certificates. -/
theorem erdosBorwein_interval_of_column_certificate
    (C : ℕ) (w : Fin (C + 1) → ℚ) (hw0 : ∀ u, 0 ≤ w u)
    (hw : ∀ u, (w u : ℝ) ≤
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec).real {u.val})
    (E O L U : ℚ) (hEhalf : (1 / 2 : ℚ) ≤ E)
    (hE : E ≤ e2FiniteCarryEvenCoefficient C 56 w)
    (hO : O ≤ e2FiniteCarryOddCoefficient C 56 w)
    (hL : L + 16 / (10 : ℚ) ^ 9 ≤ 1 / 2 + expNegTwoLower * (E - 1 / 2))
    (hU : 1 / 2 + expNegTwoUpper * (1 / 2 - O) + 16 / (10 : ℚ) ^ 9 ≤ U) :
    (L : ℝ) ≤ pZeroErdosBorwein ∧ pZeroErdosBorwein ≤ (U : ℝ) := by
  apply erdosBorwein_interval_of_carry_bounds E O L U hEhalf _ _ hL hU
  · have hE' : (E : ℝ) ≤ (e2FiniteCarryEvenCoefficient C 56 w : ℝ) := by exact_mod_cast hE
    exact hE'.trans (e2FiniteCarryEvenCoefficient_le_probability _ C 56 w hw0 hw)
  · have hO' : (O : ℝ) ≤ (e2FiniteCarryOddCoefficient C 56 w : ℝ) := by exact_mod_cast hO
    have hmass := probability_le_one_sub_e2FiniteCarryOddCoefficient _ C 56 w hw0 hw
    linarith only [hO', hmass]

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.erdosBorwein_column_mass_lower_of_mark_certificate
#print axioms LambertDigits.Certificates.erdosBorwein_column_mass_lower_of_mark_certificate
#check @LambertDigits.Certificates.erdosBorwein_interval_of_column_certificate
#print axioms LambertDigits.Certificates.erdosBorwein_interval_of_column_certificate
