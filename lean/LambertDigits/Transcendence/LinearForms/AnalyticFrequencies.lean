import LambertDigits.Transcendence.LinearForms.AnalyticCWJets
import LambertDigits.Transcendence.LinearForms.ExtrapolationBudget

/-!
# Fixed frequency proximity and elementary exponential perturbation

All absolute values explicitly include negative p.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

def cwAnalyticLogHeight (b : BakerPair) : ℝ :=
  1 + Real.log (b.u : ℝ) + Real.log (b.v : ℝ)

theorem cwAnalyticLogHeight_one_le (b : BakerPair) : 1 ≤ cwAnalyticLogHeight b := by
  unfold cwAnalyticLogHeight
  linarith [Real.log_pos b.u_gt_one, Real.log_pos b.v_gt_one]

theorem cw_theta_log_error (b : BakerPair) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ) - Real.log (b.v : ℝ) =
      -cwLinearForm b p q / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold cwLinearForm
  field_simp
  ring

theorem cw_theta_log_error_abs_le (b : BakerPair) (p : ℤ) (q : ℕ)
    (hq : 1 ≤ q) (ε : ℝ) (hε : |cwLinearForm b p q| ≤ ε) :
    |(p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ) - Real.log (b.v : ℝ)| ≤ ε := by
  rw [cw_theta_log_error b p q hq, abs_div, abs_neg]
  have hqabs : |(q : ℝ)| = (q : ℝ) := abs_of_nonneg (Nat.cast_nonneg q)
  rw [hqabs]
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact (div_le_self (abs_nonneg _) hqr).trans hε

theorem cw_theta_log_norm_le (b : BakerPair) (p : ℤ) (q : ℕ)
    (hq : 1 ≤ q) (hΛ : |cwLinearForm b p q| ≤ 1) :
    |(p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ)| ≤ Real.log (b.v : ℝ) + 1 := by
  have hd := cw_theta_log_error_abs_le b p q hq 1 hΛ
  have hb : 0 ≤ Real.log (b.v : ℝ) := (Real.log_pos b.v_gt_one).le
  calc
    _ = |((p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ) - Real.log (b.v : ℝ)) +
        Real.log (b.v : ℝ)| := by congr 1; ring
    _ ≤ |(p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ) - Real.log (b.v : ℝ)| +
        |Real.log (b.v : ℝ)| := abs_add_le _ _
    _ ≤ Real.log (b.v : ℝ) + 1 := by rw [abs_of_nonneg hb]; linarith

theorem cw_analytic_frequency_log_norm_le (b : BakerPair) (p : ℤ) (q i j : ℕ)
    (hq : 1 ≤ q) (hΛ : |cwLinearForm b p q| ≤ 1) :
    ‖(Real.log (b.u : ℝ) : ℂ) *
      ((i : ℂ) + (j : ℂ) * ((p : ℂ) / (q : ℂ)))‖ ≤
      cwAnalyticLogHeight b * ((i : ℝ) + (j : ℝ)) := by
  have ha : 0 ≤ Real.log (b.u : ℝ) := (Real.log_pos b.u_gt_one).le
  have hb : 0 ≤ Real.log (b.v : ℝ) := (Real.log_pos b.v_gt_one).le
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hcast : (Real.log (b.u : ℝ) : ℂ) *
      ((i : ℂ) + (j : ℂ) * ((p : ℂ) / (q : ℂ))) =
      ((Real.log (b.u : ℝ) * ((i : ℝ) + (j : ℝ) * ((p : ℝ) / (q : ℝ))) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hnear := cw_theta_log_norm_le b p q hq hΛ
  calc
    _ = |(i : ℝ) * Real.log (b.u : ℝ) +
        (j : ℝ) * ((p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ))| := by congr 1; ring
    _ ≤ |(i : ℝ) * Real.log (b.u : ℝ)| +
        |(j : ℝ) * ((p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ))| := abs_add_le _ _
    _ = (i : ℝ) * Real.log (b.u : ℝ) +
        (j : ℝ) * |(p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ)| := by
      rw [abs_of_nonneg (mul_nonneg hi ha), abs_mul, abs_of_nonneg hj]
    _ ≤ (i : ℝ) * Real.log (b.u : ℝ) + (j : ℝ) * (Real.log (b.v : ℝ) + 1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hnear hj)
    _ ≤ cwAnalyticLogHeight b * ((i : ℝ) + (j : ℝ)) := by
      unfold cwAnalyticLogHeight
      nlinarith

theorem cw_scaled_point_norm_le (J S : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (S : ℝ)) :
    ‖z / (2 : ℂ) ^ J‖ ≤ 6 * (S : ℝ) := by
  simp only [norm_div, norm_pow, Complex.norm_ofNat]
  apply (div_le_iff₀ (pow_pos (by norm_num) _)).mpr
  nlinarith

theorem cw_support_radius_bound (L S J i : ℕ) (z : ℂ)
    (hi : i * 2 ^ J ≤ L) (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (S : ℝ)) :
    (i : ℝ) * ‖z‖ ≤ 6 * (L : ℝ) * (S : ℝ) := by
  have hir : (i : ℝ) * (2 : ℝ) ^ J ≤ L := by exact_mod_cast hi
  calc
    _ ≤ (i : ℝ) * (6 * (2 : ℝ) ^ J * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg i)
    _ = 6 * ((i : ℝ) * (2 : ℝ) ^ J) * (S : ℝ) := by ring
    _ ≤ 6 * (L : ℝ) * (S : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hir (by norm_num)) (Nat.cast_nonneg S)

theorem cw_analytic_phase_norm_le (b : BakerPair) (p : ℤ) (q L S J i j : ℕ)
    (z : ℂ) (hq : 1 ≤ q) (hΛ : |cwLinearForm b p q| ≤ 1)
    (hi : i * 2 ^ J ≤ L) (hj : j * 2 ^ J ≤ L)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (S : ℝ)) :
    ‖(Real.log (b.u : ℝ) : ℂ) *
      ((i : ℂ) + (j : ℂ) * ((p : ℂ) / (q : ℂ))) * z‖ ≤
      12 * cwAnalyticLogHeight b * (L : ℝ) * (S : ℝ) := by
  rw [norm_mul]
  have hc := cw_analytic_frequency_log_norm_le b p q i j hq hΛ
  have hi' := cw_support_radius_bound L S J i z hi hz
  have hj' := cw_support_radius_bound L S J j z hj hz
  have hA : 0 ≤ cwAnalyticLogHeight b := by linarith [cwAnalyticLogHeight_one_le b]
  calc
    _ ≤ (cwAnalyticLogHeight b * ((i : ℝ) + (j : ℝ))) * ‖z‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg z)
    _ = cwAnalyticLogHeight b * ((i : ℝ) * ‖z‖ + (j : ℝ) * ‖z‖) := by ring
    _ ≤ cwAnalyticLogHeight b * (12 * (L : ℝ) * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA
    _ = _ := by ring

/-- Multiplicative exponential perturbation of a single complex summand. -/
theorem complex_mul_exp_sub_self_norm_le (a w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖a * Complex.exp w - a‖ ≤ ‖a‖ * (2 * ‖w‖) := by
  have hid : a * Complex.exp w - a = a * (Complex.exp w - 1) := by ring
  rw [hid, norm_mul]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hw) (norm_nonneg a)

/-- Finite perturbation; a vanishing summand requires no phase value. -/
theorem finite_exponential_perturbation_bound {ι : Type*} [Fintype ι]
    (a w : ι → ℂ) (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (ha : ∀ i, ‖a i‖ ≤ M) (hw : ∀ i, a i ≠ 0 → ‖w i‖ ≤ E) :
    ‖∑ i, a i * Complex.exp (w i) - ∑ i, a i‖ ≤
      (Fintype.card ι : ℝ) * M * (2 * E) := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖a i * Complex.exp (w i) - a i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, M * (2 * E) := by
      apply Finset.sum_le_sum
      intro i _hi
      by_cases hz : a i = 0
      · simpa only [hz, zero_mul, sub_self, norm_zero] using
          (mul_nonneg hM (mul_nonneg (by norm_num) hE))
      · have hwi := hw i hz
        exact (complex_mul_exp_sub_self_norm_le (a i) (w i) (hwi.trans hE1)).trans
          (mul_le_mul (ha i) (mul_le_mul_of_nonneg_left hwi (by norm_num))
            (by positivity) hM)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticLogHeight_one_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_theta_log_error
#print axioms LambertDigits.Transcendence.LinearForms.cw_theta_log_error_abs_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_theta_log_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_frequency_log_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_scaled_point_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_support_radius_bound
#print axioms LambertDigits.Transcendence.LinearForms.cw_analytic_phase_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.complex_mul_exp_sub_self_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.finite_exponential_perturbation_bound
