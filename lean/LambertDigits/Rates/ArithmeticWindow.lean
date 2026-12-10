import LambertDigits.Rates.ArithmeticModel

/-!
# Actual optimized prime window

The optimized window contains the original active window eventually. This
proves its mass and logarithmic loss estimates from the existing theorem,
while retaining the actual new finite prime set throughout.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Topology Classical

namespace LambertDigits.Rates.Arithmetic

variable {a : ℕ}

theorem oldD_le_D_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, d.dilationNat Y ≤ D d Y := by
  filter_upwards [(nu_tendsto d).eventually_ge_atTop 1] with Y hν
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  change Real.sqrt (d.activeNu (Y : ℝ)) ≤ (nu d Y) ^ dilationExponent
  rw [d.activeNu_eq]
  change Real.sqrt (nu d Y) ≤ (nu d Y) ^ dilationExponent
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hν (by linarith [dilationExponent_bounds.1])

theorem oldN_le_N_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, d.activeSampleSizeNat Y ≤ N d Y := by
  filter_upwards [oldD_le_D_eventually d] with Y hY
  exact Nat.mul_le_mul_right Y hY

theorem oldZ_le_z_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, d.activeWindowUpper (Y : ℝ) ≤ z d Y := by
  filter_upwards [oldN_le_N_eventually d] with Y hY
  rw [d.activeWindowUpper_eq, ← d.activeSampleSizeNat_cast]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hY)
    (inv_nonneg.mpr (pow_nonneg (d.activeScale_pos (Y : ℝ)).le _))

theorem oldPrimes_subset_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, d.activeWindowPrimes (Y : ℝ) ⊆ primes d Y := by
  filter_upwards [oldZ_le_z_eventually d] with Y hY
  intro p hp
  have ho := (d.mem_activeWindowPrimes (Nat.cast_nonneg Y) p).mp hp
  rw [d.activeWindowUpper_eq] at hY
  apply (mem_primes d Y p).mpr
  exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.trans hY⟩

theorem oldMu_le_mu_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, d.activeWindowMass (Y : ℝ) ≤ mu d Y := by
  filter_upwards [oldPrimes_subset_eventually d] with Y hY
  rw [d.activeWindowMass_eq_sum_inv]
  exact sum_le_sum_of_subset_of_nonneg hY (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))

theorem lambda_le_Y_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, lambda d Y ≤ (Y : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (LambertDigits.Pisot.Transfer.eventually_active_mass_le_y (LambertDigits.Normality.Divergence.primeIndicator d.P₀))
  simpa only [LambertDigits.Normality.Divergence.primeIndicatorMass_eq] using h

theorem z_le_Y_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, z d Y ≤ (Y : ℝ) := by
  filter_upwards [D_le_lambda_eventually d, lambda_le_Y_eventually d,
    eventually_ge_atTop (1 : ℕ)] with Y hD hmass hY
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : (0 : ℝ) ≤ Y := by positivity
  have hN : (N d Y : ℝ) ≤ (Y : ℝ) ^ (2 : ℕ) := by
    unfold N
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (hD.trans hmass) hy0]
  have hpow : (2 : ℝ) ≤ lambda d Y ^ (4 : ℕ) := by
    have h := d.activeScale_ge_two (Y : ℝ)
    nlinarith [sq_nonneg (lambda d Y), sq_nonneg (lambda d Y ^ 2 - 2)]
  have hp0 : 0 < lambda d Y ^ (4 : ℕ) := pow_pos (d.activeScale_pos _) _
  have he : 2 * (lambda d Y ^ (4 : ℕ))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hp0]
    simpa using hpow
  calc
    z d Y ≤ ((Y : ℝ) ^ (2 : ℕ)) ^ ((lambda d Y ^ (4 : ℕ))⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hN (inv_nonneg.mpr hp0.le)
    _ = (Y : ℝ) ^ ((2 : ℝ) * (lambda d Y ^ (4 : ℕ))⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
      norm_num
    _ ≤ (Y : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy he
    _ = (Y : ℝ) := Real.rpow_one _

theorem mu_le_lambda_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, mu d Y ≤ lambda d Y := by
  filter_upwards [z_le_Y_eventually d] with Y hY
  have hsub : primes d Y ⊆ Y.primesLE.filter (fun p => p ∈ d.P₀) := by
    intro p hp
    obtain ⟨hpp, hpP, hlo, hhi⟩ := (mem_primes d Y p).mp hp
    apply mem_filter.mpr
    exact ⟨Nat.mem_primesLE.mpr ⟨by exact_mod_cast hhi.trans hY, hpp⟩, hpP⟩
  have hs := sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p) : ∀ p ∈
      Y.primesLE.filter (fun p => p ∈ d.P₀), p ∉ primes d Y → (0 : ℝ) ≤ (p : ℝ)⁻¹)
  change (∑ p ∈ primes d Y, (p : ℝ)⁻¹) ≤
    2 + ∑ p ∈ (⌊(Y : ℝ)⌋₊).primesLE.filter (fun p => p ∈ d.P₀), (p : ℝ)⁻¹
  rw [Nat.floor_natCast]
  linarith

theorem mu_bounds_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, lambda d Y / 2 ≤ mu d Y ∧ mu d Y ≤ lambda d Y := by
  have hold := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually d.eventually_activeWindowMass_bounds
  filter_upwards [hold, oldMu_le_mu_eventually d, mu_le_lambda_eventually d]
    with Y hold hlo hhi
  exact ⟨hold.1.trans hlo, hhi⟩

theorem mu_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) : Tendsto (mu d) atTop atTop := by
  apply tendsto_atTop_mono' atTop _
    ((lambda_tendsto d).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [mu_bounds_eventually d] with Y hY
  exact hY.1

/-- A logarithmic bound for the actual lost mass, sufficient for the optimized exponent. -/
theorem mu_loss_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
      |mu d Y - lambda d Y| ≤ 16 * nu d Y + C := by
  obtain ⟨C, hC, hbound⟩ := d.activeWindowMass_error_log
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hbound,
    oldMu_le_mu_eventually d, mu_le_lambda_eventually d] with Y hbound hlo hhi
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  have hl := (abs_le.mp hbound).1
  change -(16 * nu d Y + C) ≤ d.activeWindowMass (Y : ℝ) - lambda d Y at hl
  linarith

#print axioms mu_bounds_eventually
#print axioms mu_loss_eventually

end LambertDigits.Rates.Arithmetic
