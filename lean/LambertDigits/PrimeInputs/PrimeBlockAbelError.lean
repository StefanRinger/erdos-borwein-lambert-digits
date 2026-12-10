import LambertDigits.PrimeInputs.PrimeBlockAbel

/-!
# The uniform partial-summation error

A fixed prime-log error power of two suffices for both small-height
ranges. The main term δ remains explicitly visible inside the error.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.PrimeInputs

theorem continuous_on_prime_abel_weight (t : ℝ) {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (primeAbelWeight t) (Set.Icc a b) := by
  intro x hx
  exact (has_deriv_at_prime_abel_weight t (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

theorem continuous_on_deriv_prime_abel_weight (t : ℝ) {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (primeAbelWeight t)) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun x : ℝ => primeAbelWeight t x *
      (((t : ℂ) * Complex.I - 1 - (Real.log x : ℂ)⁻¹) / (x : ℂ))) (Set.Icc a b) := by
    intro x hx
    have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx1).ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    have hlc : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx1).ne'
    have hw := (has_deriv_at_prime_abel_weight t hx1).continuousAt
    have hl := Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx0)
    exact (hw.mul ((continuousAt_const.sub (hl.inv₀ hlc)).div
      Complex.continuous_ofReal.continuousAt hxc)).continuousWithinAt
  apply hcont.congr
  intro x hx
  exact (has_deriv_at_prime_abel_weight t (lt_of_lt_of_le ha hx.1)).deriv

/-- The linear main term is integrated using the product rule,
without asymptotic omission. -/
theorem integral_prime_abel_weight_main (t : ℝ) {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) :
    (∫ y in Set.Ioc a b, primeAbelWeight t y) =
      primeAbelWeight t b * (b : ℂ) - primeAbelWeight t a * (a : ℂ) -
      ∫ y in Set.Ioc a b, deriv (primeAbelWeight t) y * (y : ℂ) := by
  have hf := continuous_on_prime_abel_weight t (b := b) ha
  have hd := continuous_on_deriv_prime_abel_weight t (b := b) ha
  have hprod := intervalIntegral.integral_deriv_mul_eq_sub
    (u := primeAbelWeight t) (u' := deriv (primeAbelWeight t))
    (v := fun y : ℝ => (y : ℂ)) (v' := fun _ => (1 : ℂ))
    (a := a) (b := b)
    (fun y hy => by
      have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
      exact (has_deriv_at_prime_abel_weight t
        (lt_of_lt_of_le ha hy'.1)).differentiableAt.hasDerivAt)
    (fun y _ => (hasDerivAt_id y).ofReal_comp)
    (hd.intervalIntegrable_of_Icc hab)
    intervalIntegrable_const
  have hif : IntegrableOn (primeAbelWeight t) (Set.Ioc a b) :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hid : IntegrableOn (fun y => deriv (primeAbelWeight t) y * (y : ℂ))
      (Set.Ioc a b) :=
    (hd.mul Complex.continuous_ofReal.continuousOn).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  simp only [mul_one, intervalIntegral.integral_of_le hab] at hprod
  rw [integral_add hid hif] at hprod
  exact (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using hprod)

/-- The exact error identity before any estimate. -/
theorem prime_block_sum_sub_main {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (δ : ℂ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    primeBlockSum χ t a b - δ * (∫ y in Set.Ioc a b, primeAbelWeight t y) =
      primeAbelWeight t b * (primeLogSum χ b - δ * (b : ℂ)) -
      primeAbelWeight t a * (primeLogSum χ a - δ * (a : ℂ)) -
      ∫ y in Set.Ioc a b,
        deriv (primeAbelWeight t) y * (primeLogSum χ y - δ * (y : ℂ)) := by
  have hA : IntegrableOn (fun y => deriv (primeAbelWeight t) y * primeLogSum χ y)
      (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc (primeLogCoeff χ)
      (le_of_lt (lt_trans zero_lt_one ha))
      (integrable_on_deriv_prime_abel_weight t ha)).mono_set Set.Ioc_subset_Icc_self
  have hY : IntegrableOn (fun y => deriv (primeAbelWeight t) y * (y : ℂ))
      (Set.Ioc a b) :=
    ((continuous_on_deriv_prime_abel_weight t ha).mul
      Complex.continuous_ofReal.continuousOn).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have he : (∫ y in Set.Ioc a b,
        deriv (primeAbelWeight t) y * (primeLogSum χ y - δ * (y : ℂ))) =
      (∫ y in Set.Ioc a b, deriv (primeAbelWeight t) y * primeLogSum χ y) -
      δ * (∫ y in Set.Ioc a b, deriv (primeAbelWeight t) y * (y : ℂ)) := by
    have hp : (fun y : ℝ => deriv (primeAbelWeight t) y *
        (primeLogSum χ y - δ * (y : ℂ))) =
      (fun y : ℝ => deriv (primeAbelWeight t) y * primeLogSum χ y -
        δ * (deriv (primeAbelWeight t) y * (y : ℂ))) := by
      funext y
      ring
    rw [hp, integral_sub hA (hY.const_mul δ), integral_const_mul]
  rw [he, prime_block_sum_abel_of_one_lt χ t ha hab,
    integral_prime_abel_weight_main t ha hab]
  ring

/-- The integrated positive error kernel is controlled solely by
its lower endpoint. Constant one is deliberately nonsharp. -/
theorem integral_inv_mul_log_cube_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ y in Set.Ioc a b, (1 : ℝ) / (y * (Real.log y) ^ (3 : ℕ))) ≤
      1 / (Real.log a) ^ (2 : ℕ) := by
  let F : ℝ → ℝ := fun y => -((Real.log y) ^ (2 : ℕ))⁻¹ / 2
  have hd : ∀ y ∈ Set.Icc a b,
      HasDerivAt F ((1 : ℝ) / (y * (Real.log y) ^ (3 : ℕ))) y := by
    intro y hy
    have hy1 : 1 < y := lt_of_lt_of_le ha hy.1
    have hy0 : y ≠ 0 := (lt_trans zero_lt_one hy1).ne'
    have hl : Real.log y ≠ 0 := (Real.log_pos hy1).ne'
    have h := (((Real.hasDerivAt_log hy0).pow 2).inv (pow_ne_zero 2 hl)).neg.div_const 2
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp [hy0, hl]
    <;> ring
  have hcont : ContinuousOn (fun y : ℝ => (1 : ℝ) / (y * (Real.log y) ^ (3 : ℕ)))
      (Set.Icc a b) := by
    intro y hy
    have hy1 : 1 < y := lt_of_lt_of_le ha hy.1
    have hy0 : y ≠ 0 := (lt_trans zero_lt_one hy1).ne'
    have hl : Real.log y ≠ 0 := (Real.log_pos hy1).ne'
    exact (continuousAt_const.div (continuousAt_id.mul
      ((Real.continuousAt_log hy0).pow 3)) (mul_ne_zero hy0 (pow_ne_zero 3 hl))).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hd y (by simpa only [Set.uIcc_of_le hab] using hy))
    (hcont.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_of_le hab] at he
  rw [he]
  dsimp [F]
  have ha2 : 0 ≤ ((Real.log a) ^ (2 : ℕ))⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hb2 : 0 ≤ ((Real.log b) ^ (2 : ℕ))⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  rw [one_div]
  linarith

private theorem prime_abel_endpoint_error {t a x E : ℝ} {z : ℂ}
    (ha : 1 < a) (hax : a ≤ x) (hloga : 1 ≤ Real.log a) (hE : 0 ≤ E)
    (hz : ‖z‖ ≤ E * x / (Real.log x) ^ (2 : ℕ)) :
    ‖primeAbelWeight t x * z‖ ≤ E / (Real.log a) ^ (2 : ℕ) := by
  have hx1 : 1 < x := lt_of_lt_of_le ha hax
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hlogax : Real.log a ≤ Real.log x :=
    Real.log_le_log (lt_trans zero_lt_one ha) hax
  have hp : (Real.log a) ^ (2 : ℕ) ≤ (Real.log x) ^ (3 : ℕ) := by
    have hsq : (Real.log a) ^ (2 : ℕ) ≤ (Real.log x) ^ (2 : ℕ) := by gcongr
    have hxlog : 1 ≤ Real.log x := hloga.trans hlogax
    have hm := mul_le_mul_of_nonneg_left hxlog (sq_nonneg (Real.log x))
    nlinarith
  calc
    _ = (1 / (x * Real.log x)) * ‖z‖ := by rw [norm_mul, norm_prime_abel_weight t hx1]
    _ ≤ (1 / (x * Real.log x)) * (E * x / (Real.log x) ^ (2 : ℕ)) := by gcongr
    _ = E / (Real.log x) ^ (3 : ℕ) := by field_simp <;> ring
    _ ≤ E / (Real.log a) ^ (2 : ℕ) :=
      (div_le_div_iff₀ (pow_pos hlx 3) (sq_pos_of_pos hla)).mpr
        (mul_le_mul_of_nonneg_left hp hE)

/-- A uniform prime-log error power of two gives the fully quantitative
Abel error bound. -/
theorem prime_block_sum_error_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (δ : ℂ) {a b E : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hloga : 1 ≤ Real.log a) (hE : 0 ≤ E)
    (hA : ∀ y ∈ Set.Icc a b,
      ‖primeLogSum χ y - δ * (y : ℂ)‖ ≤ E * y / (Real.log y) ^ (2 : ℕ)) :
    ‖primeBlockSum χ t a b - δ * (∫ y in Set.Ioc a b, primeAbelWeight t y)‖ ≤
      E * (|t| + 4) / (Real.log a) ^ (2 : ℕ) := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hcoeff : 0 ≤ E * (|t| + 2) := by positivity
  have hkernel : IntegrableOn (fun y : ℝ =>
      E * (|t| + 2) / (y * (Real.log y) ^ (3 : ℕ))) (Set.Ioc a b) := by
    have hc : ContinuousOn (fun y : ℝ =>
        E * (|t| + 2) / (y * (Real.log y) ^ (3 : ℕ))) (Set.Icc a b) := by
      intro y hy
      have hy1 : 1 < y := lt_of_lt_of_le ha hy.1
      have hy0 : y ≠ 0 := (lt_trans zero_lt_one hy1).ne'
      have hl : Real.log y ≠ 0 := (Real.log_pos hy1).ne'
      exact (continuousAt_const.div (continuousAt_id.mul
        ((Real.continuousAt_log hy0).pow 3)) (mul_ne_zero hy0 (pow_ne_zero 3 hl))).continuousWithinAt
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint : ‖∫ y in Set.Ioc a b,
      deriv (primeAbelWeight t) y * (primeLogSum χ y - δ * (y : ℂ))‖ ≤
      E * (|t| + 2) / (Real.log a) ^ (2 : ℕ) := by
    calc
      _ ≤ ∫ y in Set.Ioc a b,
          E * (|t| + 2) / (y * (Real.log y) ^ (3 : ℕ)) := by
        apply norm_integral_le_of_norm_le hkernel
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hyc : y ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hy
        have hy1 : 1 < y := lt_of_lt_of_le ha hyc.1
        have hy0 : 0 < y := lt_trans zero_lt_one hy1
        have hly : 0 < Real.log y := Real.log_pos hy1
        have hlogay : Real.log a ≤ Real.log y :=
          Real.log_le_log (lt_trans zero_lt_one ha) hyc.1
        rw [norm_mul]
        calc
          _ ≤ ((|t| + 2) / (y ^ 2 * Real.log y)) *
              (E * y / (Real.log y) ^ (2 : ℕ)) :=
            mul_le_mul (norm_deriv_prime_abel_weight_le t hy1 (hloga.trans hlogay))
              (hA y hyc) (norm_nonneg _) (by positivity)
          _ = _ := by field_simp <;> ring
      _ = E * (|t| + 2) *
          (∫ y in Set.Ioc a b, (1 : ℝ) / (y * (Real.log y) ^ (3 : ℕ))) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ ≤ E * (|t| + 2) * (1 / (Real.log a) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left (integral_inv_mul_log_cube_le ha hab) hcoeff
      _ = _ := by ring
  have hEa := prime_abel_endpoint_error (t := t) ha le_rfl hloga hE (hA a ⟨le_rfl, hab⟩)
  have hEb := prime_abel_endpoint_error (t := t) ha hab hloga hE (hA b ⟨hab, le_rfl⟩)
  rw [prime_block_sum_sub_main χ t δ ha hab]
  calc
    _ ≤ ‖primeAbelWeight t b * (primeLogSum χ b - δ * (b : ℂ)) -
          primeAbelWeight t a * (primeLogSum χ a - δ * (a : ℂ))‖ +
        ‖∫ y in Set.Ioc a b,
          deriv (primeAbelWeight t) y * (primeLogSum χ y - δ * (y : ℂ))‖ := norm_sub_le _ _
    _ ≤ (‖primeAbelWeight t b * (primeLogSum χ b - δ * (b : ℂ))‖ +
          ‖primeAbelWeight t a * (primeLogSum χ a - δ * (a : ℂ))‖) +
        ‖∫ y in Set.Ioc a b,
          deriv (primeAbelWeight t) y * (primeLogSum χ y - δ * (y : ℂ))‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ (E / (Real.log a) ^ (2 : ℕ) + E / (Real.log a) ^ (2 : ℕ)) +
        E * (|t| + 2) / (Real.log a) ^ (2 : ℕ) := add_le_add (add_le_add hEb hEa) hint
    _ = _ := by ring

#print axioms prime_block_sum_error_le

end LambertDigits.PrimeInputs
