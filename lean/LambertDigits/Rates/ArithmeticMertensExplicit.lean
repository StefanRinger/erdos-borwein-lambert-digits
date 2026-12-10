import LambertDigits.Rates.MertensReciprocalExplicit
import LambertDigits.Rates.ArithmeticVarianceCenter
import LambertDigits.Rates.RealRate

/-! Explicit active-mass thresholds for the actual omitted prime windows. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

theorem activeMass_le_primeReciprocal (P : Set ℕ) (Y : ℝ) :
    activeMass P Y≤2+LambertDigits.Arithmetic.Model.primeReciprocal Y := by
  unfold activeMass LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum LambertDigits.Arithmetic.Model.primeReciprocal
    PrimeGapNormality.Prime.mertensPrimeReciprocalSum
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) (filter_subset (fun p : ℕ => p ∈ P) (⌊Y⌋₊.primesLE))
    (fun p _ _=>inv_nonneg.mpr (Nat.cast_nonneg p)))

/-- The active mass has a global, explicit logarithmic envelope. -/
theorem activeMass_le_loglog_add {Y : ℝ} (hY : 3≤Y) :
    d.activeScale Y≤log (log Y)+98 := by
  have h := (abs_le.mp (primeReciprocal_abs_sub_loglog_le hY)).2
  have hb := activeMass_le_primeReciprocal d.P₀ Y
  change activeMass d.P₀ Y≤_
  linarith

theorem lambda_large_scale (Y : ℕ) (hlambda : 4096≤lambda d Y) :
    3≤Y ∧ exp (lambda d Y-98)≤log (Y:ℝ) := by
  have hcrude := activeMass_nat_le d.P₀ Y
  change lambda d Y≤(Y:ℝ)+2 at hcrude
  have hY : 3≤Y := by
    have hYr : (3:ℝ)≤Y := by linarith
    exact_mod_cast hYr
  refine ⟨hY,?_⟩
  have hYreal : (3:ℝ)≤Y := by exact_mod_cast hY
  have hlog : 0<log (Y:ℝ) := log_pos (by linarith)
  have hb := activeMass_le_loglog_add d hYreal
  have he := exp_le_exp.mpr (show lambda d Y-98≤log (log (Y:ℝ)) by linarith)
  simpa only [exp_log hlog] using he

/-- The literal upper cutoff passes the explicit Mertens window threshold
as soon as the active mass is at least 4096. -/
theorem log_z_ge_ninetytwo_of_mass (Y : ℕ) (hlambda : 4096≤lambda d Y) :
    92≤log (z d Y) := by
  obtain ⟨hY,hlY⟩ := lambda_large_scale d Y hlambda
  have hY0 : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hYN : (Y:ℝ)≤N d Y := by exact_mod_cast Y_le_N d Y
  have hN0 : (0:ℝ)<N d Y := hY0.trans_le hYN
  have hm := d.activeScale_pos (Y:ℝ)
  have hh : lambda d Y/2≤lambda d Y-98 := by linarith
  have hp := pow_le_pow_left₀ (by linarith : 0≤lambda d Y/2) hh 6
  have he := pow_div_factorial_le_exp (lambda d Y-98) (by linarith : 0≤lambda d Y-98) 6
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at he
  have hp' : lambda d Y^6/46080≤exp (lambda d Y-98) := by
    have hb := div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ)≤720)
    have heq : (lambda d Y/2)^6/720=lambda d Y^6/46080 := by ring
    rw [heq] at hb
    exact hb.trans (by convert he using 1 <;> norm_num)
  have hsquare : (92*46080:ℝ)≤lambda d Y^2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hsquare (pow_nonneg hm.le 4)
  have hpoly : 92*lambda d Y^4≤lambda d Y^6/46080 := by nlinarith only [hprod]
  have hlogN : 92*lambda d Y^4≤log (N d Y:ℝ) :=
    ((hpoly.trans hp').trans hlY).trans (log_le_log hY0 hYN)
  unfold z
  rw [log_rpow hN0,mul_comm,←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hm 4)).mpr hlogN

theorem exp_ninetytwo_le_z_of_mass (Y : ℕ) (hlambda : 4096≤lambda d Y) :
    exp (92:ℝ)≤z d Y := by
  have h := exp_le_exp.mpr (log_z_ge_ninetytwo_of_mass d Y hlambda)
  have hN0 : (0:ℝ)<N d Y := by
    obtain ⟨hY,_⟩ := lambda_large_scale d Y hlambda
    exact_mod_cast (show 0<N d Y from (by omega : 0<Y).trans_le (Y_le_N d Y))
  have hzpos : 0<z d Y := rpow_pos_of_pos hN0 _
  simpa only [exp_log hzpos] using h

/-- The omitted upper prime window has its literal four-nu bound with an explicit mass threshold. -/
theorem full_upper_window_le_of_mass (Y : ℕ) (hlambda : 4096≤lambda d Y) :
    LambertDigits.Arithmetic.Model.primeWindow (z d Y) ((3*N d Y:ℕ):ℝ)≤4*nu d Y+2 := by
  obtain ⟨hY,_⟩ := lambda_large_scale d Y hlambda
  have hN : (3:ℝ)≤N d Y := by exact_mod_cast hY.trans (Y_le_N d Y)
  have hN0 : (0:ℝ)<N d Y := by linarith
  have hN1 : 1<(N d Y:ℝ) := by linarith
  have hm := d.activeScale_pos (Y:ℝ)
  have hp1 : 1≤lambda d Y^4 := one_le_pow₀ (by linarith : 1≤lambda d Y)
  have hzN : z d Y≤(N d Y:ℝ) := by
    have hi : (lambda d Y^4)⁻¹≤1 := inv_le_one_of_one_le₀ hp1
    have hh := rpow_le_rpow_of_exponent_le hN1.le hi
    simpa only [z,rpow_one] using hh
  have hz3 : 3≤z d Y := by
    have he := exp_ninetytwo_le_z_of_mass d Y hlambda
    linarith [add_one_le_exp (92:ℝ)]
  have hlogz := log_z_ge_ninetytwo_of_mass d Y hlambda
  have hM := primeWindow_explicit_bound hz3 (show z d Y≤((3*N d Y:ℕ):ℝ) by push_cast;linarith)
  have hM1 := hM.trans ((div_le_one (by linarith : 0<log (z d Y))).mpr hlogz)
  have hPrime := (abs_le.mp hM1).2
  rw [log_log_z_eq d Y hN1] at hPrime
  have hLog3 : log (3:ℝ)≤log (N d Y:ℝ) := log_le_log (by norm_num) hN
  have hLogDouble : log (3*(N d Y:ℝ))≤2*log (N d Y:ℝ) := by
    rw [log_mul (by norm_num) hN0.ne']
    linarith
  have hLogLog : log (log (3*(N d Y:ℝ)))≤log (log (N d Y:ℝ))+1 := by
    have hh := log_le_log (log_pos (by linarith : 1<3*(N d Y:ℝ))) hLogDouble
    rw [log_mul (by norm_num) (log_pos hN1).ne'] at hh
    linarith [erdos_log_two_upper]
  push_cast at hPrime ⊢
  linarith

/-- The omitted lower prime window has a fixed explicit additive constant. -/
theorem lower_prime_window_le_of_mass (Y : ℕ) (hlambda : 4096≤lambda d Y) :
    primeReciprocalSum (D d Y) (w d Y)≤nu d Y+99 := by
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
  have hlν := log_le_self hnu0.le
  linarith

end
end LambertDigits.Rates.Arithmetic
