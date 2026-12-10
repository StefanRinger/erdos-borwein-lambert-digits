import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # Finite irrationality type from a real linear-form bound

All six axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`.

Only the existing notions `HasFiniteType` and `logarithmicHeight` from
`LambertDigits.Resonance.Geometry.Converse` are used. The height comparison estimate is
also taken from there. The only new part is the elementary conversion
for two real quantities and a positive prefactor. No algebraic linear-form
bound is asserted.

For α = x/y ≥ 0, A = max 2 (1+α), and a bound with C ≥ 0, c > 0,
the witnesses are κ = max 2 (C+1) and c₀ = min 1 (c A^(-C)/y).
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

open LambertDigits.Resonance.Geometry.Converse

/-- The existing linear-form adapter with real quantities in
place of two natural-number logarithm bases. -/
theorem linearForm_abs_eq_real_ratio {x y : ℝ} (hy : 0 < y)
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    |(q : ℝ) * x - (p : ℝ) * y| =
      ((q : ℝ) * y) * |x / y - (p : ℝ) / q| := by
  have hqR : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have heq : ((q : ℝ) * y) * (x / y - (p : ℝ) / q) =
      (q : ℝ) * x - (p : ℝ) * y := by
    field_simp [hy.ne', hqR.ne']
  rw [← heq, abs_mul, abs_of_pos (mul_pos hqR hy)]

/-- A polynomial height lower bound with an arbitrary positive
prefactor gives the unchanged notion `HasFiniteType`.

The extra unit in the type comes from division by q. -/
theorem finiteType_of_real_linearForm_bound {x y C c : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hC : 0 ≤ C) (hc : 0 < c)
    (hlin : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c * logarithmicHeight p q ^ (-C) ≤
        |(q : ℝ) * x - (p : ℝ) * y|) :
    HasFiniteType (x / y) := by
  let α : ℝ := x / y
  let A : ℝ := max 2 (1 + α)
  let κ : ℝ := max 2 (C + 1)
  let c₀ : ℝ := min 1 (c * A ^ (-C) / y)
  have hα : 0 ≤ α := div_nonneg hx hy.le
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA : 0 < A := by linarith
  have hκ2 : 2 ≤ κ := le_max_left _ _
  have hκC : C + 1 ≤ κ := le_max_right _ _
  have hc₀ : 0 < c₀ :=
    lt_min (by norm_num) (div_pos (mul_pos hc (Real.rpow_pos_of_pos hA _)) hy)
  have hc₀1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀A : c₀ ≤ c * A ^ (-C) / y := min_le_right _ _
  refine ⟨κ, c₀, hκ2, hc₀, ?_⟩
  intro p q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by linarith
  by_cases hfar : 1 ≤ |α - (p : ℝ) / q|
  · have hpow : (q : ℝ) ^ (-κ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hq1 (show -κ ≤ 0 by linarith)
      simpa only [Real.rpow_zero] using h
    calc
      c₀ * (q : ℝ) ^ (-κ) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hpow hc₀.le
      _ = c₀ := mul_one _
      _ ≤ 1 := hc₀1
      _ ≤ _ := hfar
  · have hnear : |α - (p : ℝ) / q| < 1 := lt_of_not_ge hfar
    have hheight : logarithmicHeight p q ≤ A * (q : ℝ) :=
      logarithmicHeight_le_scale_mul hα p hq hnear
    have hraw : c * (A * (q : ℝ)) ^ (-C) ≤
        ((q : ℝ) * y) * |α - (p : ℝ) / q| := by
      calc
        c * (A * (q : ℝ)) ^ (-C) ≤ c * logarithmicHeight p q ^ (-C) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (logarithmicHeight_pos p q)
              hheight (by linarith)) hc.le
        _ ≤ _ := by
          simpa only [linearForm_abs_eq_real_ratio hy p hq] using hlin p q hq
    have hnorm : c * (A * (q : ℝ)) ^ (-C) / ((q : ℝ) * y) ≤
        |α - (p : ℝ) / q| := by
      apply (div_le_iff₀ (mul_pos hqR hy)).mpr
      nlinarith
    have hqpow : (q : ℝ) ^ (-(C + 1)) = (q : ℝ) ^ (-C) / (q : ℝ) := by
      rw [show -(C + 1) = -C - 1 by ring, Real.rpow_sub hqR, Real.rpow_one]
    have hrewrite : c * (A * (q : ℝ)) ^ (-C) / ((q : ℝ) * y) =
        (c * A ^ (-C) / y) * (q : ℝ) ^ (-(C + 1)) := by
      rw [Real.mul_rpow hA.le hqR.le, hqpow]
      field_simp [hy.ne', hqR.ne']
    have hpow := Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hκC)
    calc
      c₀ * (q : ℝ) ^ (-κ) ≤ c₀ * (q : ℝ) ^ (-(C + 1)) :=
        mul_le_mul_of_nonneg_left hpow hc₀.le
      _ ≤ (c * A ^ (-C) / y) * (q : ℝ) ^ (-(C + 1)) :=
        mul_le_mul_of_nonneg_right hc₀A (Real.rpow_nonneg hqR.le _)
      _ = c * (A * (q : ℝ)) ^ (-C) / ((q : ℝ) * y) := hrewrite.symm
      _ ≤ _ := hnorm

/-- Existence form of the real conversion; C and c may depend on x,y. -/
theorem finiteType_of_real_linearForm_lower_bound {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y)
    (hlin : ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        c * logarithmicHeight p q ^ (-C) ≤
          |(q : ℝ) * x - (p : ℝ) * y|) :
    HasFiniteType (x / y) := by
  obtain ⟨C, hC, c, hc, hlin⟩ := hlin
  exact finiteType_of_real_linearForm_bound hx hy hC.le hc hlin

/-- Exactly the finite type of the real logarithm quotient.
Algebraic integrality is not needed in this elementary adapter;
it belongs to the linear-form input still to be supplied separately. -/
theorem log_ratio_finiteType_of_linearForm_lower_bound {β : ℝ} {a : ℕ}
    (hβ : 1 < β) (ha : 2 ≤ a)
    (hlin : ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        c * logarithmicHeight p q ^ (-C) ≤
          |(q : ℝ) * Real.log β - (p : ℝ) * Real.log (a : ℝ)|) :
    HasFiniteType (Real.log β / Real.log (a : ℝ)) := by
  exact finiteType_of_real_linearForm_lower_bound (Real.log_pos hβ).le
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega))) hlin

/-- Irrationality removes the nonzero restriction from a real
linear-form bound, for all integer numerators and q ≥ 1. -/
theorem real_linearForm_ne_zero_of_irrational {x y : ℝ}
    (hy : 0 < y) (hirr : Irrational (x / y)) (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * x - (p : ℝ) * y ≠ 0 := by
  have hqR : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  intro hzero
  have hratio : x / y = (p : ℝ) / (q : ℝ) := by
    apply (div_eq_div_iff hy.ne' hqR.ne').mpr
    nlinarith
  exact hirr.ne_rational p (q : ℤ) (by simpa only [Int.cast_natCast] using hratio)

/-- Adapter for a bound valid only for nonvanishing linear forms,
under explicitly supplied irrationality. -/
theorem log_ratio_finiteType_of_nonzero_linearForm_lower_bound {β : ℝ} {a : ℕ}
    (hβ : 1 < β) (ha : 2 ≤ a)
    (hirr : Irrational (Real.log β / Real.log (a : ℝ)))
    (hlin : ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        (q : ℝ) * Real.log β - (p : ℝ) * Real.log (a : ℝ) ≠ 0 →
        c * logarithmicHeight p q ^ (-C) ≤
          |(q : ℝ) * Real.log β - (p : ℝ) * Real.log (a : ℝ)|) :
    HasFiniteType (Real.log β / Real.log (a : ℝ)) := by
  obtain ⟨C, hC, c, hc, hlin⟩ := hlin
  apply log_ratio_finiteType_of_linearForm_lower_bound hβ ha
  refine ⟨C, hC, c, hc, ?_⟩
  intro p q hq
  apply hlin p q hq
  exact real_linearForm_ne_zero_of_irrational
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega))) hirr p hq

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.linearForm_abs_eq_real_ratio
#print axioms LambertDigits.Transcendence.LinearForms.finiteType_of_real_linearForm_bound
#print axioms LambertDigits.Transcendence.LinearForms.finiteType_of_real_linearForm_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.log_ratio_finiteType_of_linearForm_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.real_linearForm_ne_zero_of_irrational
#print axioms LambertDigits.Transcendence.LinearForms.log_ratio_finiteType_of_nonzero_linearForm_lower_bound
