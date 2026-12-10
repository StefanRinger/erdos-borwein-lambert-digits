import LambertDigits.MultiValue.Model.Exponential.ConcreteSelection

/-! # Numerical hypotheses for the actual multi-value atom

All quantities in this interface are deterministic functions of the
scale. The finite-source theorem proves the atom from these displayed
inequalities; no atom probability or causal property occurs as a field.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential

namespace SelectionParameters
variable {rank : ℕ} (P : SelectionParameters rank)

/-- The selected-card and reserve contributions to the normalized tail. -/
def tailFactor (a : ℝ) (J : ℕ) : ℝ :=
  a ^ (-P.gap) / (1 - a ^ (-P.gap)) + (J : ℝ) * a ^ (-(P.H : ℝ))

theorem tailFactor_nonneg {a : ℝ} (ha : 1 < a) (J : ℕ) : 0 ≤ P.tailFactor a J := by
  have hratio : a ^ (-P.gap) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt ha (neg_neg_of_pos P.gap_pos)
  exact add_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _))

end SelectionParameters

/-- Real-size version of the true normalized target bound. -/
theorem real_normalized_target_bound {a base alpha m s CT iota : ℝ}
    (ha : 1 < a) (hbase : 0 < base) (hlog : Real.log a * alpha = Real.log base)
    (hCT : 0 ≤ CT) (ell : ℕ)
    (hiota : iota ≤ CT / base ^ ell) (hs : -alpha * (ell : ℝ) + 2 * m ≤ s) :
    iota / a ^ s ≤ CT * a ^ (-2 * m) := by
  have ha₀ : 0 < a := lt_trans (by norm_num) ha
  have hpower : a ^ (-alpha * (ell : ℝ)) = 1 / base ^ ell := by
    rw [← Real.rpow_natCast base ell]
    simp only [Real.rpow_def_of_pos ha₀, Real.rpow_def_of_pos hbase, one_div, ← Real.exp_neg]
    congr 1
    rw [← hlog]
    ring
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ha₀ s)).mpr
  calc
    iota ≤ CT / base ^ ell := hiota
    _ = CT * a ^ (-alpha * (ell : ℝ)) := by rw [hpower]; ring
    _ ≤ CT * a ^ (s - 2 * m) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)) hCT
    _ = (CT * a ^ (-2 * m)) * a ^ s := by
      rw [mul_assoc, ← Real.rpow_add ha₀]
      congr 2
      ring

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

include C in
/-- Every active value is a valid real exponential base. -/
theorem pivotValue_one_lt (P : CellParameters rank) : 1 < (a P.pivot : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (d.two_le_value P.pivot)

/-- Explicit numerical scale data.
-/
structure ActualAtomScales (B Y : ℕ) (P : SelectionParameters rank)
    (kappa c₀ : ℝ) : Prop where
  angle_pos : 0 < P.angle
  theta_nonneg : ∀ b, 0 ≤ P.theta b
  theta_pivot : P.theta P.pivot = 1
  class_logs : ∀ b, Real.log (a P.pivot : ℝ) * P.theta b = Real.log (a b : ℝ)
  base_log : Real.log (a P.pivot : ℝ) * P.angle = Real.log (B : ℝ)
  kappa_ge_two : 2 ≤ kappa
  c_pos : 0 < c₀
  finite_type : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
    c₀ * (q : ℝ) ^ (-kappa) ≤ |P.angle - (p : ℝ) / q|
  height_large : (16 : ℝ) ≤ P.H
  radius_large : 16 ≤ P.L0
  height_square : (P.H : ℝ) ^ 2 ≤ C.mean Y P.pivot
  pivot_bulk : ((P.L0 : ℝ) + 4) * P.H ≤ C.mean Y P.pivot / 2
  window_large : ∀ c : C.ActualCell Y P,
    multiMantissaThreshold (C.pivotValue_one_lt P) kappa_ge_two c_pos finite_type
      P.pivot theta_pivot ≤
      cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2
  threshold_pos : 0 < P.threshold
  probability_pos : 0 < C.theta Y
  gap_bound : P.rhoMax a * (a P.pivot : ℝ) ^ (-4 * (P.H : ℝ)) *
      (1 + P.tailFactor (a P.pivot) (C.J Y)) <
      1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)|
  width_bound : ∀ c : C.ActualCell Y P,
    (1 / |(d.coeff 1 : ℝ)|) * (a P.pivot : ℝ) ^ (-2 * P.totalMean (C.mean Y)) +
      P.rhoMax a * P.tailFactor (a P.pivot) (C.J Y) ≤
      P.rhoMin a * Real.log (a P.pivot : ℝ) * cellWidth kappa
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2)
  budget_bound : ∀ c : C.ActualCell Y P,
    Real.exp (5 * (P.L0 : ℝ)) *
      (4 * (cellWindowLength P.angle (P.effectiveMean (C.mean Y))
        (P.center P.pivot) P.H c.2 : ℝ) * cellWidth kappa
        (cellWindowLength P.angle (P.effectiveMean (C.mean Y))
          (P.center P.pivot) P.H c.2) * ((2 * P.L0 + 1) ^ (rank - 1) : ℕ)) /
        P.threshold ≤ C.theta Y

end ModelData

#print axioms real_normalized_target_bound

end LambertDigits.MultiValue.Model.Exponential
