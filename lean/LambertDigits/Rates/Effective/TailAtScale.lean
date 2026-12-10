import LambertDigits.Rates.Effective.TailKernel
import LambertDigits.Rates.TailProbability

/-! # The common signed-tail bound at each finite scale

`thm:rate`: all side conditions are displayed numerical tests on
the actual optimized arithmetic parameters. The next module derives
them simultaneously from one explicit mass threshold.
-/

noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- The actual common signed-tail probability has an explicit exponential
majorant whenever the finite arithmetic tests hold. -/
theorem tailEvent_probability_explicit_at (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (Y : ℕ) (hQ : 2 * Q d Y ≤ N d Y)
    (hJ : J d B Y ≤ N d Y) (hD : (D d Y : ℝ) ≤ lambda d Y)
    (hmass : activeMass d.P₀ (4 * (N d Y : ℝ)) ≤ lambda d Y + 1) :
    averageAPBadProbability (fun _ n => tailEvent d B Y n) (N d Y) (Q d Y) ≤
      commonTailConstant d B * lambda d Y^2 * exp (-(7/2:ℝ)*lambda d Y) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : 0 < (B : ℝ) := by linarith
  have hmassTwo := d.activeScale_ge_two (Y : ℝ)
  have hmassPos : 0 < lambda d Y := by change 0 < d.activeScale (Y : ℝ); linarith
  have hC := residueTailConstant_pos d hB
  have hE := tailErrorConstant_nonneg d B
  have hCt := commonTailConstant_pos d hB
  have herror := fractionalForwardError_le_constant d hB (2 * N d Y)
  have hactual := activeResidueCommonTailBound_explicit d hB (g := d.coeff)
    (fun _ _ => rfl) (Q_pos d Y) hQ (D d Y) (ell d Y) (d.tailPaddingNat B Y) hJ
  have hexp : exp (activeMass d.P₀ (4 * (N d Y : ℝ))/2) ≤
      exp (1/2) * exp (lambda d Y/2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hlinear : lambda d Y ≤ lambda d Y^2 * exp (lambda d Y/2) := by
    have he := one_le_exp (show 0 ≤ lambda d Y/2 by positivity)
    have hp : lambda d Y ≤ lambda d Y^2 := by change 2 ≤ lambda d Y at hmassTwo; nlinarith
    exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (lambda d Y))])
  have hnum : residueTailConstant d B * (D d Y : ℝ)^2 *
      exp (activeMass d.P₀ (4 * (N d Y : ℝ))/2) +
      (D d Y : ℝ) * fractionalForwardError (B : ℝ) d.tailExponent
        (momentConstant d) (2*N d Y) ≤
      commonTailConstant d B * lambda d Y^2 * exp (lambda d Y/2) := by
    calc
      _ ≤ (residueTailConstant d B * exp (1/2)) * lambda d Y^2 * exp (lambda d Y/2) +
          tailErrorConstant d B * lambda d Y^2 * exp (lambda d Y/2) := by
        apply add_le_add
        · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (D d Y)) hD 2
          have hp := mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp
            (exp_pos _).le (by positivity)
          convert hp using 1 <;> ring
        · calc
            _ ≤ (D d Y : ℝ) * tailErrorConstant d B :=
              mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg _)
            _ ≤ lambda d Y * tailErrorConstant d B := mul_le_mul_of_nonneg_right hD hE
            _ ≤ (lambda d Y^2 * exp (lambda d Y/2)) * tailErrorConstant d B :=
              mul_le_mul_of_nonneg_right hlinear hE
            _ = _ := by ring
      _ = _ := by unfold commonTailConstant; ring
  calc
    _ ≤ (residueTailConstant d B * (D d Y : ℝ)^2 *
        exp (activeMass d.P₀ (4 * (N d Y : ℝ))/2) +
        (D d Y : ℝ) * fractionalForwardError (B : ℝ) d.tailExponent
          (momentConstant d) (2*N d Y)) /
        ((B : ℝ)^d.tailPaddingNat B Y)^d.tailExponent := hactual
    _ ≤ (commonTailConstant d B * lambda d Y^2 * exp (lambda d Y/2)) /
        ((B : ℝ)^d.tailPaddingNat B Y)^d.tailExponent :=
      div_le_div_of_nonneg_right hnum (rpow_nonneg (pow_nonneg hB0.le _) _)
    _ ≤ (commonTailConstant d B * lambda d Y^2 * exp (lambda d Y/2)) /
        exp (4*lambda d Y) := div_le_div_of_nonneg_left (by positivity)
          (exp_pos _) (d.exp_activeScale_le_tailPadding_power hB Y)
    _ = commonTailConstant d B * lambda d Y^2 *
        (exp (lambda d Y/2) * exp (-4*lambda d Y)) := by
      rw [div_eq_mul_inv, ← exp_neg]
      ring
    _ = _ := by rw [← exp_add]; congr 2; ring

/-- The finite common-source rarity is at most the reciprocal logarithmic
mass, with an explicit additional test on the numerical tail coefficient. -/
theorem tailEvent_probability_inv_nu_at (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) (Y : ℕ) (hQ : 2 * Q d Y ≤ N d Y)
    (hJ : J d B Y ≤ N d Y) (hD : (D d Y : ℝ) ≤ lambda d Y)
    (hmass : activeMass d.P₀ (4 * (N d Y : ℝ)) ≤ lambda d Y + 1)
    (hC : commonTailConstant d B ≤ lambda d Y) :
    averageAPBadProbability (fun _ n => tailEvent d B Y n) (N d Y) (Q d Y) ≤
      1 / nu d Y := by
  have hmassTwo := d.activeScale_ge_two (Y : ℝ)
  have hnu := activeNu_pos d (Y : ℝ)
  have hnuMass : nu d Y ≤ lambda d Y := log_le_self (d.activeScale_pos (Y : ℝ)).le
  exact (tailEvent_probability_explicit_at d hB Y hQ hJ hD hmass).trans
    ((common_tail_majorant_le_inv (by change 2 ≤ lambda d Y at hmassTwo; linarith) hC).trans
      (one_div_le_one_div_of_le hnu hnuMass))

end LambertDigits.Rates.Effective
