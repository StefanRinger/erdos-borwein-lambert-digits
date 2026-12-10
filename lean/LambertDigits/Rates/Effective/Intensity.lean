import LambertDigits.Rates.Effective.ArithmeticTests

/-! # Explicit window intensity and cell height

`thm:rate`: the actual active window loses at most `5 * nu + 4`.
Consequently one common mass threshold controls the center and the
cell height at every later scale, for every divergent active set.
-/

noncomputable section
open Finset Real LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Normality.Divergence
open LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

theorem upper_cutoff_le_scale (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) : z d Y ≤ (Y : ℝ) := by
  have hm := mass_ge_4096 d B Y hmass
  obtain ⟨hY, _⟩ := lambda_large_scale d Y hm
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hy0 : (0:ℝ) ≤ Y := Nat.cast_nonneg _
  have hD := dilation_le_quarter_mass d B Y hmass
  have hc := activeMass_nat_le d.P₀ Y
  change lambda d Y ≤ (Y:ℝ)+2 at hc
  have hDY : (D d Y : ℝ) ≤ Y := by linarith
  have hN : (N d Y : ℝ) ≤ (Y:ℝ)^2 := by
    unfold N
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hDY hy0]
  have hp0 : 0 < lambda d Y^4 := pow_pos (d.activeScale_pos _) _
  have he : 2 * (lambda d Y^4)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hp0]
    nlinarith [sq_nonneg (lambda d Y^2-2)]
  calc
    z d Y ≤ ((Y:ℝ)^2)^((lambda d Y^4)⁻¹) :=
      rpow_le_rpow (Nat.cast_nonneg _) hN (inv_nonneg.mpr hp0.le)
    _ = (Y:ℝ)^((2:ℝ)*(lambda d Y^4)⁻¹) := by
      rw [← rpow_natCast, ← rpow_mul hy0]
      norm_num
    _ ≤ (Y:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hy he
    _ = (Y:ℝ) := rpow_one _

theorem small_cutoff_prefix_le_nu (d : MStarDataDiv a) (Y : ℕ)
    (hmass : 4096 ≤ lambda d Y) (hnu : 198 ≤ nu d Y) :
    LambertDigits.Arithmetic.Model.primeReciprocal (w d Y : ℝ) ≤ nu d Y := by
  have hmass0 := d.activeScale_pos (Y:ℝ)
  have hwNat : 3 ≤ w d Y := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    have hp : lambda d Y ≤ lambda d Y^12 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ lambda d Y)
        (by decide : (1:ℕ) ≤ 12)
    linarith
  have hw : (3:ℝ) ≤ w d Y := by exact_mod_cast hwNat
  have hprefix := (abs_le.mp (primeReciprocal_abs_sub_loglog_le hw)).2
  have hlog : log (w d Y:ℝ) ≤ 12*nu d Y := by
    have hh := log_le_log (by linarith : (0:ℝ) < w d Y)
      (Nat.floor_le (by positivity : 0 ≤ lambda d Y^12))
    simpa only [log_pow, nu, activeNu, Nat.cast_ofNat] using hh
  have hnu0 : 0 < nu d Y := by linarith
  have hll := log_le_log (log_pos (by linarith : (1:ℝ) < w d Y)) hlog
  rw [log_mul (by norm_num : (12:ℝ) ≠ 0) hnu0.ne'] at hll
  have h12 : log (12:ℝ) ≤ 3 := by
    rw [show (12:ℝ)=3*4 by norm_num, log_mul (by norm_num) (by norm_num), log_four_eq_two_log_two]
    linarith [erdos_log_three_upper, erdos_log_two_upper]
  have hl := LambertDigits.Rates.log_le_sqrt hnu0
  have hs : sqrt (nu d Y) ≤ nu d Y/2 := by
    apply (sqrt_le_left (by linarith : 0 ≤ nu d Y/2)).mpr
    nlinarith
  linarith

theorem intensity_loss_bound (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    lambda d Y - (5*nu d Y+4) ≤ mu d Y ∧ mu d Y ≤ lambda d Y := by
  have hm := mass_ge_4096 d B Y hmass
  have hn := nu_ge_198 d B Y hmass
  have hlo := small_cutoff_prefix_le_nu d Y hm hn
  have hhi := full_upper_window_le_of_mass d Y hm
  have hzY := upper_cutoff_le_scale d B Y hmass
  let U := Y.primesLE.filter (fun p => p ∈ d.P₀)
  let V := U.filter (fun p => ¬ p ≤ w d Y)
  have hsplit := sum_filter_add_sum_filter_not U (fun p => p ≤ w d Y)
    (fun p : ℕ => (p:ℝ)⁻¹)
  have hsplit' := sum_filter_add_sum_filter_not V (fun p : ℕ => (p:ℝ) ≤ z d Y)
    (fun p : ℕ => (p:ℝ)⁻¹)
  have hlow : U.filter (fun p => p ≤ w d Y) ⊆ (w d Y).primesLE := by
    intro p hp
    obtain ⟨hp, hw⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hw, (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
  have hmid : V.filter (fun p : ℕ => (p:ℝ) ≤ z d Y) ⊆ primes d Y := by
    intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨hu, hw⟩ := mem_filter.mp hp
    obtain ⟨hpY, hpP⟩ := mem_filter.mp hu
    apply (mem_activePrimeWindow d.P₀ (w d Y) p (z d Y)).mpr
    exact ⟨(Nat.mem_primesLE.mp hpY).2, hpP, by omega,
      (Nat.le_floor_iff (rpow_nonneg (Nat.cast_nonneg _) _)).mpr hz⟩
  have hupp : V.filter (fun p : ℕ => ¬ (p:ℝ) ≤ z d Y) ⊆
      (3*N d Y).primesLE.filter (fun p : ℕ => z d Y < (p:ℝ)) := by
    intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨hu, _⟩ := mem_filter.mp hp
    obtain ⟨hpY, _⟩ := mem_filter.mp hu
    obtain ⟨hpN, hpr⟩ := Nat.mem_primesLE.mp hpY
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by have := Y_le_N d Y; omega, hpr⟩,
      lt_of_not_ge hz⟩
  have hlowsum := sum_le_sum_of_subset_of_nonneg hlow (f := fun p : ℕ => (p:ℝ)⁻¹)
    (fun _ _ _ => by positivity)
  have hmidsum := sum_le_sum_of_subset_of_nonneg hmid (f := fun p : ℕ => (p:ℝ)⁻¹)
    (fun _ _ _ => by positivity)
  have huppsum := sum_le_sum_of_subset_of_nonneg hupp (f := fun p : ℕ => (p:ℝ)⁻¹)
    (fun _ _ _ => by positivity)
  have hloweq : (∑ p ∈ (w d Y).primesLE, (p:ℝ)⁻¹) = LambertDigits.Arithmetic.Model.primeReciprocal (w d Y:ℝ) := by
    simp only [LambertDigits.Arithmetic.Model.primeReciprocal, Nat.floor_natCast,
      PrimeGapNormality.Prime.mertensPrimeReciprocalSum]
  rw [hloweq] at hlowsum
  change (∑ p ∈ V.filter (fun p : ℕ => (p:ℝ) ≤ z d Y), (p:ℝ)⁻¹) ≤ mu d Y at hmidsum
  have huppsum' : (∑ p ∈ V.filter (fun p : ℕ => ¬ (p:ℝ) ≤ z d Y), (p:ℝ)⁻¹) ≤
      LambertDigits.Arithmetic.Model.primeWindow (z d Y) ((3*N d Y:ℕ):ℝ) := by
    simpa only [LambertDigits.Arithmetic.Model.primeWindow, Nat.floor_natCast] using huppsum
  have hU : lambda d Y = 2 + ∑ p ∈ U, (p:ℝ)⁻¹ := by
    simp only [lambda, MStarDataDiv.activeScale, activeMass,
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum, Nat.floor_natCast, U]
  constructor
  · change (∑ p ∈ U.filter (fun p => p ≤ w d Y), (p:ℝ)⁻¹) +
      (∑ p ∈ V, (p:ℝ)⁻¹) = _ at hsplit
    linarith
  · have hsub : primes d Y ⊆ U := by
      intro p hp
      obtain ⟨hpp, hpP, _, hzp⟩ := (mem_primes d Y p).mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by exact_mod_cast hzp.trans hzY, hpp⟩, hpP⟩
    have hs := sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => (p:ℝ)⁻¹)
      (fun _ _ _ => by positivity)
    change mu d Y ≤ _ at hs
    linarith

/-- The literal intensity and deterministic center obey uniform
finite inequalities needed by both Q4 and Q5. -/
theorem intensity_center_bounds (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    lambda d Y/2 ≤ mu d Y ∧ mu d Y ≤ lambda d Y ∧
      144 ≤ mu d Y ∧ (vbar d Y : ℝ) < mu d Y := by
  have hm := mass_ge_4096 d B Y hmass
  have hn := nu_ge_198 d B Y hmass
  have hv := vbar_le_six_nu_at d Y hm hn
  have hloss := intensity_loss_bound d B Y hmass
  have he := pow_div_factorial_le_exp (nu d Y) (by linarith : 0 ≤ nu d Y) 2
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] at he
  rw [show nu d Y = log (lambda d Y) from rfl, exp_log (d.activeScale_pos _)] at he
  change (nu d Y)^2/2 ≤ lambda d Y at he
  have hhalf : lambda d Y/2 ≤ mu d Y := by nlinarith [sq_nonneg (nu d Y-100)]
  refine ⟨hhalf, hloss.2, by linarith, ?_⟩
  nlinarith [sq_nonneg (nu d Y-100)]

/-- The actual integer cell height has two explicit square-root bounds. -/
theorem cell_height_bounds (d : MStarDataDiv a) (B Y : ℕ)
    (hmass : arithmeticMassThreshold d B ≤ lambda d Y) :
    sqrt (lambda d Y)/3 ≤ (cellH d Y : ℝ) ∧
      (cellH d Y : ℝ) ≤ sqrt (lambda d Y) ∧
      lambda d Y ≤ 8*(cellH d Y : ℝ)^2 := by
  obtain ⟨hlo, hhi, h144, _⟩ := intensity_center_bounds d B Y hmass
  have hmu0 := mu_nonneg d Y
  have hfloor : sqrt (mu d Y) < (cellH d Y : ℝ)+1 := Nat.lt_floor_add_one _
  have hfloor' : (cellH d Y : ℝ) ≤ sqrt (mu d Y) := Nat.floor_le (sqrt_nonneg _)
  have hs := sq_sqrt hmu0
  have hs0 := sqrt_nonneg (mu d Y)
  have hH1 : (1:ℝ) ≤ cellH d Y := by nlinarith
  have hmuH : mu d Y ≤ 4*(cellH d Y : ℝ)^2 := by
    nlinarith [sq_nonneg ((cellH d Y : ℝ)-1)]
  have hmassH : lambda d Y ≤ 8*(cellH d Y : ℝ)^2 := by linarith
  refine ⟨?_, hfloor'.trans (sqrt_le_sqrt hhi), hmassH⟩
  have hr := sq_sqrt (d.activeScale_pos (Y:ℝ)).le
  have hr0 := sqrt_nonneg (lambda d Y)
  nlinarith [sq_nonneg (cellH d Y : ℝ)]

end LambertDigits.Rates.Effective
