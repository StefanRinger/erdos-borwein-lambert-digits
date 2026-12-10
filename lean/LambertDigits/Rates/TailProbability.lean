import LambertDigits.Rates.ArithmeticData
import LambertDigits.Rates.ArithmeticWindow
import LambertDigits.Rates.MassTransfer
import LambertDigits.Normality.Divergence.CommonTail
import LambertDigits.Pisot.Transfer.ActiveFrameworkScales

/-! # The literal common-tail probability at the optimized cutoff

The existing fractional-moment estimate is used on the complete common
arithmetic source. No independent-row replacement is made.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
namespace LambertDigits.Rates.Arithmetic
variable {a : ℕ}

theorem lambda_div_Y_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (fun Y : ℕ => lambda d Y / (Y : ℝ)) atTop (𝓝 0) := by
  have h := (LambertDigits.Pisot.Transfer.active_mass_div_y_tendsto (LambertDigits.Normality.Divergence.primeIndicator d.P₀)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, LambertDigits.Normality.Divergence.primeIndicatorMass_eq] using h

theorem four_D_le_Y_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, 4 * D d Y ≤ Y := by
  filter_upwards [D_le_lambda_eventually d, (lambda_div_Y_tendsto_zero d).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 4), eventually_gt_atTop (0 : ℕ)] with Y hD hratio hY
  have hy : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have h := (div_le_iff₀ hy).mp hratio
  exact_mod_cast (show (4 : ℝ) * D d Y ≤ Y by linarith)

theorem activeMass_four_N_le_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      LambertDigits.Normality.Divergence.activeMass d.P₀ (4 * (N d Y : ℝ)) ≤ lambda d Y + 1 := by
  have hX := ((N_tendsto d).const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually
    all_activeMass_sqrt_loss_eventually
  filter_upwards [hX, four_D_le_Y_eventually d] with Y hmass hD
  have hDy : (4 : ℝ) * D d Y ≤ Y := by exact_mod_cast hD
  have hroot : sqrt (4 * (N d Y : ℝ)) ≤ Y := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    unfold N
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hDy (Nat.cast_nonneg Y)]
  have hYN : (Y : ℝ) ≤ 4 * (N d Y : ℝ) := by
    have h := Y_le_N d Y
    have h' : (Y : ℝ) ≤ N d Y := by exact_mod_cast h
    linarith [show (0 : ℝ) ≤ N d Y from Nat.cast_nonneg _]
  have h := (hmass d.P₀ Y hroot hYN).1
  change LambertDigits.Normality.Divergence.activeMass d.P₀ (4 * (N d Y : ℝ)) - 1 ≤ lambda d Y at h
  linarith

/-- The exponentially small numerical majorant for the actual common event. -/
def tailMajorant (C x : ℝ) : ℝ :=
  (C * x^2 * exp (x/2) + x) * exp (-4*x)

theorem tailMajorant_mul_scale_tendsto_zero (C : ℝ) :
    Tendsto (fun x : ℝ => tailMajorant C x * x) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) (7/2)
    (by norm_num)).const_mul C
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) 4 (by norm_num)
  have h := h1.add h2
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [rpow_ofNat]
  unfold tailMajorant
  have he : exp (x/2) * exp (-4*x) = exp (-(7/2:ℝ)*x) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    C * (x^3 * exp (-(7/2:ℝ)*x)) + x^2 * exp (-4*x) =
        (C*x^2*(exp (x/2)*exp (-4*x)) + x*exp (-4*x))*x := by rw [he]; ring
    _ = _ := by ring

/-- Actual common-source rarity with an explicit exponentially small majorant. -/
theorem tailEvent_probability_majorant (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      averageAPBadProbability (fun _ n => tailEvent d B Y n)
        (N d Y) (Q d Y) ≤ tailMajorant C (lambda d Y) := by
  obtain ⟨C, T, hC, hT, hbound⟩ :=
    LambertDigits.Normality.Divergence.activeResidueCommonTailBound d hB (g := d.coeff) (fun _ _ => rfl)
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := by linarith
  let c : ℝ := exp (1/2)
  have hc : 0 < c := exp_pos _
  refine ⟨C*c, mul_pos hC hc, ?_⟩
  have hNnat : Tendsto (N d) atTop atTop := tendsto_atTop_mono (Y_le_N d) tendsto_id
  have h2N : Tendsto (fun Y => 2 * N d Y) atTop atTop :=
    tendsto_atTop_mono (fun Y => by omega) hNnat
  have hErr := (LambertDigits.Normality.Divergence.fractionalForwardError_tendsto_zero hBr d.tailExponent_pos T).comp h2N
  filter_upwards [two_Q_le_N_eventually d, oldN_le_N_eventually d,
    d.eventually_two_truncationLengthNat_le_sampleSize hB, D_le_lambda_eventually d,
    activeMass_four_N_le_eventually d,
    hErr.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with Y hQ hN hJ hD hmass hErr
  have hlen : ell d Y + d.tailPaddingNat B Y ≤ N d Y := by
    change d.truncationLengthNat B Y ≤ N d Y
    omega
  have hactual := hbound (Q_pos d Y) hQ (D d Y) (ell d Y) (d.tailPaddingNat B Y) hlen
  have hexp : exp (LambertDigits.Normality.Divergence.activeMass d.P₀ (4 * (N d Y : ℝ))/2) ≤
      c * exp (lambda d Y / 2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hnum : C * (D d Y : ℝ)^2 *
      exp (LambertDigits.Normality.Divergence.activeMass d.P₀ (4 * (N d Y : ℝ))/2) +
      (D d Y : ℝ) * LambertDigits.Normality.Divergence.fractionalForwardError (B : ℝ) d.tailExponent T (2*N d Y) ≤
      (C*c) * lambda d Y ^ 2 * exp (lambda d Y/2) + lambda d Y := by
    apply add_le_add
    · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (D d Y)) hD 2
      have hp := mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp
        (exp_pos _).le (by positivity)
      nlinarith
    · exact (mul_le_mul_of_nonneg_left hErr (Nat.cast_nonneg _)).trans (by simpa using hD)
  calc
    _ ≤ (C * (D d Y : ℝ)^2 *
        exp (LambertDigits.Normality.Divergence.activeMass d.P₀ (4 * (N d Y : ℝ))/2) +
        (D d Y : ℝ) * LambertDigits.Normality.Divergence.fractionalForwardError (B : ℝ) d.tailExponent T (2*N d Y)) /
        ((B : ℝ)^d.tailPaddingNat B Y)^d.tailExponent := hactual
    _ ≤ ((C*c)*lambda d Y^2*exp (lambda d Y/2)+lambda d Y) /
        ((B : ℝ)^d.tailPaddingNat B Y)^d.tailExponent :=
      div_le_div_of_nonneg_right hnum (rpow_nonneg (pow_nonneg hB0.le _) _)
    _ ≤ ((C*c)*lambda d Y^2*exp (lambda d Y/2)+lambda d Y) / exp (4*lambda d Y) :=
      div_le_div_of_nonneg_left (by have := d.activeScale_pos (Y : ℝ); positivity)
        (exp_pos _) (d.exp_activeScale_le_tailPadding_power hB Y)
    _ = _ := by simp only [tailMajorant, div_eq_mul_inv, ← exp_neg, neg_mul]

/-- The literal common tail costs at most `1/nu`. -/
theorem tailEvent_probability_le_inv_nu (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      averageAPBadProbability (fun _ n => tailEvent d B Y n)
        (N d Y) (Q d Y) ≤ 1 / nu d Y := by
  obtain ⟨C, hC, hmajor⟩ := tailEvent_probability_majorant d hB
  have hl := (tailMajorant_mul_scale_tendsto_zero C).comp (lambda_tendsto d)
  filter_upwards [hmajor, hl.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with Y hmaj hsmall
  have hmass := d.activeScale_pos (Y : ℝ)
  have hν := activeNu_pos d (Y : ℝ)
  have hM : tailMajorant C (lambda d Y) ≤ 1 / lambda d Y :=
    (le_div_iff₀ hmass).mpr hsmall
  have hnu : nu d Y ≤ lambda d Y := log_le_self hmass.le
  exact hmaj.trans (hM.trans (one_div_le_one_div_of_le hν hnu))

#print axioms tailEvent_probability_le_inv_nu
end LambertDigits.Rates.Arithmetic
