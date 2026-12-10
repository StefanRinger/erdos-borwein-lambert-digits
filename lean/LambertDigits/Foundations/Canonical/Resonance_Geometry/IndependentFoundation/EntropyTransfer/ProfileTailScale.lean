import LambertDigits.Resonance.ZeroBlocks.LambertCollection

/-!
# Actual moving word thresholds and polynomial log-log parameter scales

The word length may grow. The factor below is exactly the one remaining
after cancelling the threshold `(2*B^L)^(-1)` against the true fractional
tail estimate, with `b=B^eta`. A fixed positive exponential margin pays
for every fixed polynomial in log log M, including the dilation union.
No small-tail probability or fixed-alphabet continuity is an assumption.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Filter Real LambertDigits.Digits.Foundation.Resonant
open scoped Topology
noncomputable section

def profileTailLogLog (M : ℕ) : ℝ := log (log (M : ℝ))

def profileJointTailFactor (b : ℝ) (M D L J : ℕ) : ℝ :=
  (D : ℝ) * ((1 + log ((4 * M + 1 : ℕ) : ℝ)) *
    ((J + 2 : ℕ) : ℝ)^2 / b^(J-L))

def profileTailCutoff (C : ℝ) (M L : ℕ) : ℕ :=
  L + ⌈C * profileTailLogLog M⌉₊

theorem profileTailLogLog_tendsto_atTop : Tendsto profileTailLogLog atTop atTop :=
  Real.tendsto_log_atTop.comp log_nat_tendsto_atTop

theorem profileJointTailFactor_nonneg {b : ℝ} (hb : 0 ≤ b) (M D L J : ℕ) :
    0 ≤ profileJointTailFactor b M D L J := by
  have hl : 0 ≤ log ((4 * M + 1 : ℕ) : ℝ) := log_nonneg (by
    exact_mod_cast (show 1 ≤ 4 * M + 1 by omega))
  unfold profileJointTailFactor
  positivity

theorem profile_tail_log_factor_eventually :
    ∀ᶠ M : ℕ in atTop,
      1 + log ((4 * M + 1 : ℕ) : ℝ) ≤ 2 * exp (profileTailLogLog M) := by
  filter_upwards [log_nat_tendsto_atTop.eventually_ge_atTop (1 + log 5),
    eventually_ge_atTop (1 : ℕ)] with M hlog hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have harg : ((4 * M + 1 : ℕ) : ℝ) ≤ 5 * (M : ℝ) := by
    exact_mod_cast (show 4 * M + 1 ≤ 5 * M by omega)
  have hb := log_le_log (by positivity : (0 : ℝ) < ((4 * M + 1 : ℕ) : ℝ)) harg
  rw [log_mul (by norm_num : (5 : ℝ) ≠ 0) hM0.ne'] at hb
  have hlog0 : 0 < log (M : ℝ) := by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 5)]
  rw [profileTailLogLog, exp_log hlog0]
  linarith

theorem profileJointTailFactor_le_polynomial_exp
    {b C CD CJ : ℝ} {M D L J d j : ℕ}
    (hb : 1 < b) (hCD : 0 ≤ CD) (hCJ : 0 ≤ CJ)
    (hx : 0 ≤ profileTailLogLog M)
    (hlog : 1 + log ((4 * M + 1 : ℕ) : ℝ) ≤ 2 * exp (profileTailLogLog M))
    (hD : (D : ℝ) ≤ CD * profileTailLogLog M ^ d)
    (hJ : ((J + 2 : ℕ) : ℝ) ≤ CJ * profileTailLogLog M ^ j)
    (hgap : C * profileTailLogLog M ≤ ((J-L : ℕ) : ℝ)) :
    profileJointTailFactor b M D L J ≤
      (2 * CD * CJ^2) * (profileTailLogLog M ^ (d + j*2) *
        exp (-(C * log b - 1) * profileTailLogLog M)) := by
  let x := profileTailLogLog M
  have hb0 : 0 < b := by linarith
  have hlogb : 0 < log b := log_pos hb
  have hden : exp (C * log b * x) ≤ b^(J-L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0]
    apply exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hgap hlogb.le
    dsimp only [x]
    nlinarith
  have hlog0 : 0 ≤ 1 + log ((4 * M + 1 : ℕ) : ℝ) := by
    have hh := log_nonneg (show (1 : ℝ) ≤ ((4 * M + 1 : ℕ) : ℝ) by
      exact_mod_cast (show 1 ≤ 4 * M + 1 by omega))
    linarith
  have hsq : (((J + 2 : ℕ) : ℝ)^2) ≤ (CJ * x^j)^2 :=
    pow_le_pow_left₀ (by positivity) hJ 2
  have hnum := mul_le_mul (mul_le_mul hD hlog hlog0 (by positivity)) hsq
    (sq_nonneg ((J+2 : ℕ) : ℝ)) (by positivity : 0 ≤ (CD*x^d)*(2*exp x))
  have he : exp x / exp (C * log b * x) = exp (-(C * log b - 1) * x) := by
    rw [← exp_sub]
    congr 1
    ring
  change profileJointTailFactor b M D L J ≤
    (2 * CD * CJ^2) * (x ^ (d+j*2) * exp (-(C * log b - 1) * x))
  calc
    _ = ((D : ℝ) * (1 + log ((4 * M + 1 : ℕ) : ℝ)) *
        ((J+2 : ℕ) : ℝ)^2) / b^(J-L) := by unfold profileJointTailFactor; ring
    _ ≤ ((CD*x^d)*(2*exp x)*(CJ*x^j)^2) / b^(J-L) :=
      div_le_div_of_nonneg_right hnum (pow_nonneg hb0.le _)
    _ ≤ ((CD*x^d)*(2*exp x)*(CJ*x^j)^2) / exp (C*log b*x) :=
      div_le_div_of_nonneg_left (by positivity) (exp_pos _) hden
    _ = (2*CD*CJ^2) * (x^(d+j*2) * (exp x / exp (C*log b*x))) := by
      rw [pow_add, pow_mul]
      ring
    _ = _ := by rw [he]

/-- All constants and polynomial degrees are fixed before the output scale.
The tail gap has a strictly positive exponential margin. -/
theorem profileJointTailFactor_tendsto_zero
    {b C CD CJ : ℝ} (hb : 1 < b) (hCD : 0 ≤ CD) (hCJ : 0 ≤ CJ)
    (hrate : 1 < C * log b) (d j : ℕ) (D L J : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, (D M : ℝ) ≤ CD * profileTailLogLog M ^ d)
    (hJ : ∀ᶠ M in atTop, ((J M + 2 : ℕ) : ℝ) ≤ CJ * profileTailLogLog M ^ j)
    (hgap : ∀ᶠ M in atTop, C * profileTailLogLog M ≤ ((J M-L M : ℕ) : ℝ)) :
    Tendsto (fun M => profileJointTailFactor b M (D M) (L M) (J M)) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x^(d+j*2) * exp (-(C*log b-1)*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d+j*2 : ℕ) : ℝ)
        (C*log b-1) (by linarith)
  have hlim := (hp.comp profileTailLogLog_tendsto_atTop).const_mul (2*CD*CJ^2)
  simp only [mul_zero] at hlim
  apply squeeze_zero'
    (Eventually.of_forall (fun M => profileJointTailFactor_nonneg (by linarith) M (D M) (L M) (J M)))
    _ hlim
  filter_upwards [hD,hJ,hgap,profile_tail_log_factor_eventually,
    profileTailLogLog_tendsto_atTop.eventually_ge_atTop 0] with M hDM hJM hGM hlog hx
  exact profileJointTailFactor_le_polynomial_exp hb hCD hCJ hx hlog hDM hJM hGM

theorem profileTailCutoff_ge (C : ℝ) (M L : ℕ) : L ≤ profileTailCutoff C M L :=
  Nat.le_add_right _ _

theorem profileTailCutoff_gap (C : ℝ) (M L : ℕ) :
    C * profileTailLogLog M ≤ ((profileTailCutoff C M L-L : ℕ) : ℝ) := by
  simpa only [profileTailCutoff, Nat.add_sub_cancel_left] using Nat.le_ceil (C * profileTailLogLog M)

theorem profileTailCutoff_polynomial_bound {C CL : ℝ} {M L p : ℕ}
    (hC : 0 ≤ C) (hCL : 0 ≤ CL) (hp : 1 ≤ p) (hx : 1 ≤ profileTailLogLog M)
    (hL : (L : ℝ) ≤ CL * profileTailLogLog M ^ p) :
    ((profileTailCutoff C M L+2 : ℕ) : ℝ) ≤
      (CL+C+3) * profileTailLogLog M ^ p := by
  have hx0 : 0 ≤ profileTailLogLog M := by linarith
  have hc := (Nat.ceil_lt_add_one (mul_nonneg hC hx0)).le
  have hxp : profileTailLogLog M ≤ profileTailLogLog M ^ p := by
    simpa only [pow_one] using pow_le_pow_right₀ hx hp
  have hxp1 : 1 ≤ profileTailLogLog M ^ p := one_le_pow₀ hx
  have hcx := mul_le_mul_of_nonneg_left hxp hC
  unfold profileTailCutoff
  push_cast
  nlinarith

theorem profileJointTailFactor_cutoff_tendsto_zero
    {b C CD CL : ℝ} (hb : 1 < b) (hCD : 0 ≤ CD) (hCL : 0 ≤ CL)
    (hrate : 1 < C * log b) (d p : ℕ) (hp : 1 ≤ p) (D L : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, (D M : ℝ) ≤ CD * profileTailLogLog M ^ d)
    (hL : ∀ᶠ M in atTop, (L M : ℝ) ≤ CL * profileTailLogLog M ^ p) :
    Tendsto (fun M => profileJointTailFactor b M (D M) (L M)
      (profileTailCutoff C M (L M))) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    by_contra h
    have hc : C ≤ 0 := (lt_of_not_ge h).le
    have hh := mul_nonpos_of_nonpos_of_nonneg hc (log_pos hb).le
    linarith
  apply profileJointTailFactor_tendsto_zero hb hCD (by linarith : 0 ≤ CL+C+3)
    hrate d p D L (fun M => profileTailCutoff C M (L M)) hD
  · filter_upwards [hL,profileTailLogLog_tendsto_atTop.eventually_ge_atTop 1] with M hLM hx
    exact profileTailCutoff_polynomial_bound hC hCL hp hx hLM
  · exact Eventually.of_forall (fun M => profileTailCutoff_gap C M (L M))

theorem profileTailLogLog_pow_div_rpow_tendsto_zero (k : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    Tendsto (fun M : ℕ => profileTailLogLog M ^ k / (M : ℝ)^epsilon) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hepsilon).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop)
  simp only [Function.comp_apply, Real.rpow_natCast] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [profileTailLogLog_tendsto_atTop.eventually_ge_atTop 0] with M hx
    exact div_nonneg (pow_nonneg hx _) (rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [profileTailLogLog_tendsto_atTop.eventually_ge_atTop 0,
      log_nat_tendsto_atTop.eventually_ge_atTop 0] with M hx hlog
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hx (log_le_self hlog) k) (rpow_nonneg (Nat.cast_nonneg _) _)

theorem nat_loglog_polynomial_div_rpow_tendsto_zero (D : ℕ → ℕ) {CD epsilon : ℝ}
    (hCD : 0 ≤ CD) (k : ℕ) (hepsilon : 0 < epsilon)
    (hD : ∀ᶠ M in atTop, (D M : ℝ) ≤ CD * profileTailLogLog M ^ k) :
    Tendsto (fun M => (D M : ℝ)/(M : ℝ)^epsilon) atTop (𝓝 0) := by
  have hh := (profileTailLogLog_pow_div_rpow_tendsto_zero k hepsilon).const_mul CD
  simp only [mul_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun M => by positivity) _ hh
  filter_upwards [hD] with M hM
  simpa only [mul_div_assoc] using
    div_le_div_of_nonneg_right hM (rpow_nonneg (Nat.cast_nonneg M) epsilon)

theorem profileTailLogLog_pow_div_log_tendsto_zero (k : ℕ) :
    Tendsto (fun M : ℕ => profileTailLogLog M ^ k / log (M : ℝ)) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x^k * exp (-x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 (by norm_num)
  apply (hh.comp profileTailLogLog_tendsto_atTop).congr'
  filter_upwards [log_nat_tendsto_atTop.eventually_gt_atTop 0] with M hM
  simp only [Function.comp_apply, exp_neg, profileTailLogLog, exp_log hM, div_eq_mul_inv]

/-- A genuine exponential-of-polynomial log-log modulus is subpolynomial
in M. Its ratio to the actual AP sample size D(M)*M vanishes. -/
theorem exp_loglog_polynomial_modulus_ratio_tendsto_zero
    (D Q : ℕ → ℕ) (CQ : ℝ) (q : ℕ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M)
    (hQ : ∀ᶠ M in atTop, (Q M : ℝ) ≤ exp (CQ * profileTailLogLog M ^ q)) :
    Tendsto (fun M => (Q M : ℝ)/((D M*M : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun M : ℕ => CQ * profileTailLogLog M ^ q / log (M : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using
      (profileTailLogLog_pow_div_log_tendsto_zero q).const_mul CQ
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop)
  apply squeeze_zero' (Eventually.of_forall fun M => by positivity) _ hlim
  filter_upwards [hD,hQ,hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    log_nat_tendsto_atTop.eventually_gt_atTop 0,eventually_ge_atTop (1 : ℕ)]
    with M hDM hQM hsmallM hlog hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hbound : CQ * profileTailLogLog M ^ q ≤ (1/2 : ℝ)*log (M : ℝ) :=
    (div_le_iff₀ hlog).mp hsmallM
  have hQroot : (Q M : ℝ) ≤ (M : ℝ)^(1/2 : ℝ) := by
    apply hQM.trans
    rw [rpow_def_of_pos hM0]
    apply exp_le_exp.mpr
    nlinarith
  have hden : (M : ℝ) ≤ ((D M*M : ℕ) : ℝ) := by
    exact_mod_cast (show M ≤ D M*M by nlinarith)
  calc
    _ ≤ (Q M : ℝ)/(M : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM0 hden
    _ ≤ (M : ℝ)^(1/2 : ℝ)/(M : ℝ) := div_le_div_of_nonneg_right hQroot hM0.le
    _ = (M : ℝ)^(-(1/2 : ℝ)) := by
      calc
        _ = (M : ℝ)^(1/2 : ℝ)/(M : ℝ)^(1 : ℝ) := by rw [rpow_one]
        _ = (M : ℝ)^((1/2 : ℝ)-1) := (rpow_sub hM0 _ _).symm
        _ = _ := by congr 1; norm_num

theorem profile_common_tail_budget_tendsto_zero
    {b C CD CJ : ℝ} (hb : 1 < b) (hCD : 0 ≤ CD) (hCJ : 0 ≤ CJ)
    (hrate : 1 < C * log b) (d j q : ℕ) (D L J Q : ℕ → ℕ) (CQ K : ℝ)
    (hDpos : ∀ᶠ M in atTop, 1 ≤ D M)
    (hD : ∀ᶠ M in atTop, (D M : ℝ) ≤ CD * profileTailLogLog M ^ d)
    (hJ : ∀ᶠ M in atTop, ((J M+2 : ℕ) : ℝ) ≤ CJ * profileTailLogLog M ^ j)
    (hgap : ∀ᶠ M in atTop, C * profileTailLogLog M ≤ ((J M-L M : ℕ) : ℝ))
    (hQ : ∀ᶠ M in atTop, (Q M : ℝ) ≤ exp (CQ * profileTailLogLog M ^ q)) :
    Tendsto (fun M => K * profileJointTailFactor b M (D M) (L M) (J M) +
      3 * (D M : ℝ)/(M : ℝ) + (Q M : ℝ)/((D M*M : ℕ) : ℝ)) atTop (𝓝 0) := by
  have htail := (profileJointTailFactor_tendsto_zero hb hCD hCJ hrate d j D L J hD hJ hgap).const_mul K
  have hd : Tendsto (fun M => (D M : ℝ)/(M : ℝ)) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      nat_loglog_polynomial_div_rpow_tendsto_zero D hCD d (by norm_num : (0 : ℝ) < 1) hD
  have hq := exp_loglog_polynomial_modulus_ratio_tendsto_zero D Q CQ q hDpos hQ
  simpa only [mul_zero, zero_add, mul_div_assoc] using (htail.add (hd.const_mul 3)).add hq

end
end LambertDigits.Digits.Foundation.EntropyTransfer
