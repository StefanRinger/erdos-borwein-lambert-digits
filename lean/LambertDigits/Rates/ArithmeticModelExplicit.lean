import LambertDigits.Rates.EffectiveModel
import LambertDigits.Rates.ArithmeticMertensExplicit

/-! (Q1), the actual optimized source with an explicit mass cutoff. -/
namespace LambertDigits.Rates.Arithmetic
noncomputable section
open Finset Real LambertDigits.Arithmetic.Model LambertDigits.Rates.EffectiveSieve LambertDigits.Normality.Divergence
open scoped Classical
variable {a : ℕ} (d : MStarDataDiv a)

/-- The active mass bounds the actual model sample uniformly. -/
theorem lambda_le_two_loglog_N_at (Y : ℕ) (hlambda : 4096≤lambda d Y) :
    lambda d Y≤2*log (log (N d Y:ℝ)) := by
  obtain ⟨hY,_⟩ := lambda_large_scale d Y hlambda
  have hy : (1:ℝ)<Y := by exact_mod_cast (show 1<Y by omega)
  have hyn : (Y:ℝ)≤N d Y := by exact_mod_cast Y_le_N d Y
  have hl := log_le_log (by linarith : (0:ℝ)<Y) hyn
  have hll := log_le_log (log_pos hy) hl
  have hb := activeMass_le_loglog_add d (Y:=(Y:ℝ)) (by exact_mod_cast hY)
  change lambda d Y≤log (log (Y:ℝ))+98 at hb
  linarith

/-- A fixed numerical lower bound useful for every explicit model threshold. -/
theorem exp_401_large : (10^12:ℝ)≤exp 401 := by
  have he := pow_div_factorial_le_exp (401:ℝ) (by norm_num) 6
  norm_num at he ⊢
  linarith

theorem effective_model_parameter_bounds_at (Y : ℕ) (hlambda : exp (401:ℝ)≤lambda d Y) :
    exp (max 6 modelLogThreshold)≤(N d Y:ℝ) ∧
      max 65 (explicitSieveThreshold+1)≤lambda d Y ∧
      modelPrimeWeightThreshold≤z d Y := by
  have hmass : 4096≤lambda d Y := by linarith [exp_401_large]
  obtain ⟨hY,hlY⟩ := lambda_large_scale d Y hmass
  have hy0 : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hyn : (Y:ℝ)≤N d Y := by exact_mod_cast Y_le_N d Y
  have hn0 : (0:ℝ)<N d Y := hy0.trans_le hyn
  have hU : max 6 modelLogThreshold≤(10^12:ℝ)-100 := by
    apply max_le
    · norm_num
    · unfold modelLogThreshold
      apply max_le
      · linarith [exp_one_lt_three]
      · norm_num
  have hlogN : max 6 modelLogThreshold≤log (N d Y:ℝ) := by
    have hl := (hlY.trans (log_le_log hy0 hyn))
    have he := add_one_le_exp (lambda d Y-98)
    have hmass' := exp_401_large.trans hlambda
    linarith
  refine ⟨?_,?_,?_⟩
  · have hh := exp_le_exp.mpr hlogN
    simpa only [exp_log hn0] using hh
  · apply max_le
    · linarith
    · have he : exp 401=exp 400*exp 1 := by rw [←exp_add];norm_num
      have htwo : 2≤exp (1:ℝ) := exp_one_gt_two.le
      have hm := mul_le_mul_of_nonneg_left htwo (exp_pos (400:ℝ)).le
      have h400 := add_one_le_exp (400:ℝ)
      unfold explicitSieveThreshold
      rw [he] at hlambda
      nlinarith
  · apply le_trans _ (exp_ninetytwo_le_z_of_mass d Y hmass)
    unfold modelPrimeWeightThreshold
    apply max_le
    · linarith [add_one_le_exp (92:ℝ)]
    · apply exp_le_exp.mpr
      rw [log_four_eq_two_log_two]
      linarith [erdos_log_two_upper]

/-- The actual complete arithmetic count vector obeys Q1 at every scale
passing four explicit numerical checks. No asymptotic model threshold
is hidden in this statement. -/
theorem countModelTV_bound_at (B Y : ℕ) (hlambda : exp (401:ℝ)≤lambda d Y)
    (hQ : (Q d Y:ℝ)≤(N d Y:ℝ)^(1/8:ℝ))
    (hR : (countDimension d B Y:ℝ)≤lambda d Y^3) (hD : D d Y≤w d Y)
    (s : Fin (Q d Y)) : countModelTV d B Y s.val≤4/lambda d Y^4 := by
  obtain ⟨hN,hxi,hwindow⟩ := effective_model_parameter_bounds_at d Y hlambda
  have hupper := lambda_le_two_loglog_N_at d Y (by linarith [exp_401_large])
  apply fullCounts_model_explicit (N d Y) (lambda d Y) hN hxi hupper
    (Q d Y) (Q_pos d Y) hQ (countDimension d B Y) (primes d Y) hR hwindow _ s
  intro p hp
  obtain ⟨hpp,hpactive,hlo,hhi⟩ := (mem_primes d Y p).mp hp
  have hnat : w d Y<p :=
    ((LambertDigits.Resonance.ZeroBlocks.mem_activePrimeWindow d.P₀ (w d Y) p (z d Y)).mp hp).2.2.1
  exact ⟨hpp,hlo,hhi,(LambertDigits.Digits.Foundation.EntropyTransfer.dilationCRTModulus_coprime_large_prime hpp
    (hD.trans_lt hnat)).symm⟩

end
end LambertDigits.Rates.Arithmetic
