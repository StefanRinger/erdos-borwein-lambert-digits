import LambertDigits.Rates.ArithmeticRemainderExplicitMoments

/-! (Q2): the finite constant 25 at a stronger displayed mass threshold. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

theorem lower_prime_window_le_log_nu_of_mass (Y : ℕ) (hlambda : 4096≤lambda d Y) :
    primeReciprocalSum (D d Y) (w d Y)≤log (nu d Y)+99 := by
  have hm := d.activeScale_pos (Y:ℝ)
  have hnu : 1≤nu d Y := by
    have hlog := log_le_log (by norm_num : (0:ℝ)<3) (by linarith : (3:ℝ)≤lambda d Y)
    change log 3≤nu d Y at hlog
    linarith [erdos_log_three_lower]
  have hwNat : 3≤w d Y := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    have hp : lambda d Y≤lambda d Y^12 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤lambda d Y) (by decide : (1:ℕ)≤12)
    linarith
  have hw : (3:ℝ)≤w d Y := by exact_mod_cast hwNat
  have hpre : primeReciprocalSum (D d Y) (w d Y)≤LambertDigits.Arithmetic.Model.primeReciprocal (w d Y:ℝ) := by
    have hh := primeReciprocalSum_le_prefix (D d Y) (w d Y)
    simpa only [LambertDigits.Arithmetic.Model.primeReciprocal,Nat.floor_natCast,primeReciprocalSum,one_div] using hh
  have hprefix := (abs_le.mp (primeReciprocal_abs_sub_loglog_le hw)).2
  have hlog : log (w d Y:ℝ)≤12*nu d Y := by
    have hh := log_le_log (by linarith : (0:ℝ)<w d Y)
      (Nat.floor_le (by positivity : 0≤lambda d Y^12))
    simpa only [log_pow,nu,activeNu,Nat.cast_ofNat] using hh
  have hnu0 : 0<nu d Y := by linarith
  have hll := log_le_log (log_pos (by linarith : (1:ℝ)<w d Y)) hlog
  rw [log_mul (by norm_num : (12:ℝ)≠0) hnu0.ne'] at hll
  have h12 : log (12:ℝ)≤3 := by
    rw [show (12:ℝ)=3*4 by norm_num,log_mul (by norm_num) (by norm_num),log_four_eq_two_log_two]
    linarith [erdos_log_three_upper,erdos_log_two_upper]
  linarith

/-- The lower window fits one nu once the explicit logarithmic mass is 198. -/
theorem lower_prime_window_le_nu_at (Y : ℕ) (hlambda : 4096≤lambda d Y)
    (hnu : 198≤nu d Y) :
    primeReciprocalSum (D d Y) (w d Y)≤nu d Y := by
  have hlo := lower_prime_window_le_log_nu_of_mass d Y hlambda
  have hlog := LambertDigits.Rates.log_le_sqrt (by linarith : 0<nu d Y)
  have hsqrt : sqrt (nu d Y)≤nu d Y/2 := by
    apply (sqrt_le_left (by linarith : 0≤nu d Y/2)).mpr
    nlinarith
  linarith

theorem outsideMoment_le_twentyfive_at (Y : ℕ) (hlambda : 4096≤lambda d Y)
    (hnu : 198≤nu d Y)
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    outsideMomentBound (D d Y) (w d Y) (z d Y) (N d Y) (Q d Y) (3*N d Y)+1≤
      5*nu d Y+25 := by
  obtain ⟨hY,_⟩ := lambda_large_scale d Y hlambda
  have hn : 1≤N d Y := (by omega : 1≤Y).trans (Y_le_N d Y)
  have hlo := lower_prime_window_le_nu_at d Y hlambda hnu
  have hhi := full_upper_window_le_of_mass d Y hlambda
  have hb := repeatedBoundary_le_one_at d Y hb
  have hl : (1:ℝ)≤Nat.log 2 (3*N d Y) := by
    exact_mod_cast Nat.log_pos (by decide : 1<2) (by omega : 2≤3*N d Y)
  have hsmall : 4*(Q d Y:ℝ)*(Nat.sqrt (3*N d Y):ℝ)/N d Y≤repeatedBoundary d Y := by
    unfold repeatedBoundary
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hl
      (show 0≤4*(Q d Y:ℝ)*(Nat.sqrt (3*N d Y):ℝ) by positivity)
    simpa only [mul_one] using hh
  have hupper := OutsideWindow.primeReciprocalSum_floor_le_primeWindow (z d Y) (3*N d Y)
  unfold outsideMomentBound
  linarith

/-- The actual large-record entropy with the fixed additive constant 25. -/
theorem largeRecordEntropy_le_twentyfive_at (Y : ℕ) (hlambda : 4096≤lambda d Y)
    (hnu : 198≤nu d Y)
    (hD : 72≤D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(D d Y:ℝ))
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1) :
    largeRecordEntropyBudget d (N d Y) (Q d Y) (D d Y) (3*N d Y) (w d Y) (z d Y)≤
      log (5*nu d Y+25)+2 := by
  have ho := outsideMoment_le_twentyfive_at d Y hlambda hnu hb
  have he := repeatedRecordEntropy_le_one_at d Y hD hDlog hb
  have hp := outsideMomentBound_pos (D d Y) (w d Y) (z d Y) (N d Y) (Q d Y) (3*N d Y)
  have hh := log_le_log (by linarith : 0<outsideMomentBound (D d Y) (w d Y) (z d Y)
    (N d Y) (Q d Y) (3*N d Y)+1) ho
  unfold largeRecordEntropyBudget
  linarith

end
end LambertDigits.Rates.Arithmetic
