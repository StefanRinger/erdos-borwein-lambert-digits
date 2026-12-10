import LambertDigits.Rates.Pisot.Arithmetic.RecoveryDecay

/-! # The distant forward tail on the genuine optimized source -/
noncomputable section
open Filter Finset Real LambertDigits.Pisot.Transfer
open LambertDigits.Normality.Divergence (MStarDataDiv)
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
variable {a : ℕ}

/-- A fixed linear-geometric tail is bounded by a slower pure geometric
kernel, with its complete summable coefficient retained. -/
theorem linear_tail_sqrt_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    natTail (fun j : ℕ => ((j : ℝ)+1)*r^j) N ≤
      (∑' j : ℕ, ((j : ℝ)+1)*(sqrt r)^j) * (sqrt r)^N / (1-sqrt r) := by
  have hq0 : 0 < sqrt r := sqrt_pos.2 hr0
  have hq1 : sqrt r < 1 := by simpa using sqrt_lt_sqrt hr0.le hr1
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hqnorm : ‖sqrt r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos hq0] using hq1
  let C := ∑' j : ℕ, ((j : ℝ)+1)*(sqrt r)^j
  have hC : 0 ≤ C := tsum_nonneg (fun j => by positivity)
  have hpoint (j : ℕ) : ((j : ℝ)+1)*r^j ≤ C*(sqrt r)^j := by
    have hb := (summable_linear_geometric hqnorm).le_tsum j (fun _ _ => by positivity)
    have he : r^j = (sqrt r)^j*(sqrt r)^j := by
      rw [← mul_pow,← pow_two,sq_sqrt hr0.le]
    rw [he]
    calc
      _ = (((j:ℝ)+1)*(sqrt r)^j)*(sqrt r)^j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hq0.le _)
  have hh := natTail_le_natTail (summable_linear_geometric hrnorm)
    ((summable_geometric_of_norm_lt_one hqnorm).mul_left C) hpoint N
  rw [natTail_mul_left,natTail_geometric hqnorm] at hh
  simpa only [C,mul_div_assoc] using hh

theorem lambda_div_sample_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y : ℕ => LambertDigits.Rates.Arithmetic.lambda d Y /
      (LambertDigits.Rates.Arithmetic.N d Y : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ ?_ (LambertDigits.Rates.Arithmetic.lambda_div_Y_tendsto_zero d)
  · exact Eventually.of_forall (fun Y => div_nonneg (d.activeScale_pos (Y:ℝ)).le (Nat.cast_nonneg _))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with Y hY
    exact div_le_div_of_nonneg_left (d.activeScale_pos (Y:ℝ)).le
      (Nat.cast_pos.mpr hY) (by exact_mod_cast LambertDigits.Rates.Arithmetic.Y_le_N d Y)

/-- Even after multiplication by exp(3λ), the actual far-source tail
vanishes; this uses the proved growth of N relative to λ. -/
theorem recovery_far_scaled_tendsto (d : MStarDataDiv a) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun Y : ℕ =>
      natTail (fun j : ℕ => ((j : ℝ)+1)*r^j) (LambertDigits.Rates.Arithmetic.N d Y) *
        exp (3*LambertDigits.Rates.Arithmetic.lambda d Y)) atTop (𝓝 0) := by
  let q := sqrt r
  let C := ∑' j : ℕ, ((j : ℝ)+1)*q^j
  have hq0 : 0 < q := sqrt_pos.2 hr0
  have hq1 : q < 1 := by simpa [q] using sqrt_lt_sqrt hr0.le hr1
  have hlog : log q < 0 := log_neg hq0 hq1
  have hC : 0 ≤ C := tsum_nonneg (fun j => by positivity)
  have hlim := ((tendsto_exp_neg_atTop_nhds_zero.comp
    ((LambertDigits.Rates.Arithmetic.N_tendsto d).const_mul_atTop
      (show 0 < -log q/2 by linarith))).const_mul (C/(1-q)))
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun Y => mul_nonneg
      (natTail_nonneg (fun j => by positivity) _) (exp_pos _).le)
  · filter_upwards [(lambda_div_sample_tendsto_zero d).eventually_le_const
      (show 0 < -log q/6 by linarith),
    (LambertDigits.Rates.Arithmetic.N_tendsto d).eventually_gt_atTop 0] with Y hratio hN
    have hsmall := (div_le_iff₀ hN).mp hratio
    have hqpow : q^(LambertDigits.Rates.Arithmetic.N d Y) =
        exp ((LambertDigits.Rates.Arithmetic.N d Y : ℝ)*log q) := by
      rw [exp_nat_mul,exp_log hq0]
    have hproduct : q^(LambertDigits.Rates.Arithmetic.N d Y)*
        exp (3*LambertDigits.Rates.Arithmetic.lambda d Y) ≤
        exp (-((-log q/2)*(LambertDigits.Rates.Arithmetic.N d Y : ℝ))) := by
      rw [hqpow,← exp_add]
      apply exp_le_exp.mpr
      nlinarith
    have hbound := mul_le_mul_of_nonneg_right
      (linear_tail_sqrt_bound hr0 hr1 (LambertDigits.Rates.Arithmetic.N d Y))
      (exp_pos (3*LambertDigits.Rates.Arithmetic.lambda d Y)).le
    apply hbound.trans
    change (C*q^(LambertDigits.Rates.Arithmetic.N d Y)/(1-q))*exp _ ≤ _
    calc
      _ = (C/(1-q))*(q^(LambertDigits.Rates.Arithmetic.N d Y)*
          exp (3*LambertDigits.Rates.Arithmetic.lambda d Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hproduct (div_nonneg hC (sub_pos.mpr hq1).le)

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.recovery_far_scaled_tendsto
