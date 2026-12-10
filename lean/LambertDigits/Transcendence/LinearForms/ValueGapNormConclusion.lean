import LambertDigits.Transcendence.LinearForms.ValueGapDenominator
import LambertDigits.Transcendence.LinearForms.NormValueGap

/-! # The norm conclusion for the actual half-lattice elements

The concrete
integrality and field statements are established. This small adapter
requires only separate numerical upper bounds for the denominator and
house, and turns them into the exact exponential zero-or-lower-bound
statement. It does not assert that these upper bounds are complete.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

theorem real_denominator_abs_exp_lower_bound (F : Subfield ℝ) [NumberField F]
    (t : F) (D : ℕ) (A C X : ℝ) (hD : 1 ≤ D) (ht : t ≠ 0)
    (hint : IsIntegral ℤ ((D : F) * t))
    (hden : (D : ℝ) ≤ Real.exp (A * X))
    (hhouse : NumberField.house t ≤ Real.exp (C * X)) :
    Real.exp (-(((Module.finrank ℚ F : ℝ) * A +
      ((Module.finrank ℚ F - 1 : ℕ) : ℝ) * C) * X)) ≤ |(t : ℝ)| := by
  have hH : NumberField.house ((D : F) * t) ≤ (D : ℝ) * Real.exp (C * X) := by
    rw [NumberField.house_nat_mul]
    exact mul_le_mul_of_nonneg_left hhouse (Nat.cast_nonneg D)
  have h := real_denominator_abs_lower_bound F hD (Real.exp_pos _) ht hint hH
  have hpow : (D : ℝ) ^ Module.finrank ℚ F *
      Real.exp (C * X) ^ (Module.finrank ℚ F - 1) ≤
      Real.exp (((Module.finrank ℚ F : ℝ) * A +
        ((Module.finrank ℚ F - 1 : ℕ) : ℝ) * C) * X) := by
    calc
      _ ≤ Real.exp (A * X) ^ Module.finrank ℚ F *
          Real.exp (C * X) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg D) hden _) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hpos : 0 < (D : ℝ) ^ Module.finrank ℚ F *
      Real.exp (C * X) ^ (Module.finrank ℚ F - 1) := by positivity
  calc
    _ = 1 / Real.exp (((Module.finrank ℚ F : ℝ) * A +
        ((Module.finrank ℚ F - 1 : ℕ) : ℝ) * C) * X) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / ((D : ℝ) ^ Module.finrank ℚ F *
        Real.exp (C * X) ^ (Module.finrank ℚ F - 1)) :=
      one_div_le_one_div_of_le hpos hpow
    _ ≤ _ := h

/-- Norm conclusion with a fully established common denominator for the actual jet. -/
theorem cwHalfJet_zero_or_exp_lower_bound (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k s : ℕ) (c : CWCoefficients P)
    (hq : 1 ≤ q) (hr : r ≤ P.T) (hk : k ≤ P.T) (A C X : ℝ)
    (hden : (cwHalfJetDenominator P q J : ℝ) ≤ Real.exp (A * X))
    (hhouse : NumberField.house (cwHalfJetAlgebraic b P p q J r k s c) ≤
      Real.exp (C * X)) :
    cwJet b P p q J r k c ((s : ℝ) / 2) = 0 ∨
      Real.exp (-(((Module.finrank ℚ (cwRootField b) : ℝ) * A +
        ((Module.finrank ℚ (cwRootField b) - 1 : ℕ) : ℝ) * C) * X)) ≤
        |cwJet b P p q J r k c ((s : ℝ) / 2)| := by
  by_cases ht : cwHalfJetAlgebraic b P p q J r k s c = 0
  · left
    rw [← cwHalfJetAlgebraic_coe, ht]
    rfl
  · right
    rw [← cwHalfJetAlgebraic_coe]
    exact real_denominator_abs_exp_lower_bound (cwRootField b) _ _ A C X
      (cwHalfJetDenominator_pos P q J hq) ht
      (cwHalfJetAlgebraic_denominator_isIntegral b P p q J r k s hq hr hk c) hden hhouse

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.real_denominator_abs_exp_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJet_zero_or_exp_lower_bound
