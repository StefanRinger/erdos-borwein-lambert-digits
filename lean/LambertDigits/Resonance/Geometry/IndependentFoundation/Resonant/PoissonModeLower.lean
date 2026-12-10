import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.PoissonMaximum

/-!
# The actual Poisson mode has the sharp Stirling lower asymptotic

The only asymptotic input is Mathlib's proved Stirling formula.  A finite
logarithmic inequality handles every real mean between consecutive integers.
No Poisson local-limit hypothesis or assumed mode asymptotic is used.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Filter LambertDigits.Digits.Foundation.PoissonCells
open scoped Topology

noncomputable section

def poissonStirlingCorrection (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
    (n.factorial : ℝ)

theorem poissonStirlingCorrection_tendsto :
    Tendsto poissonStirlingCorrection atTop (𝓝 1) := by
  have hn : ∀ᶠ n : ℕ in atTop, (n.factorial : ℝ) ≠ 0 :=
    Eventually.of_forall (fun n => by exact_mod_cast Nat.factorial_ne_zero n)
  have hh := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp
    Stirling.factorial_isEquivalent_stirling.symm
  convert hh using 1
  ext n
  simp only [poissonStirlingCorrection, Pi.div_apply]
  congr 3
  ring

theorem poisson_numerator_ge_factorial_core {μ : ℝ} (hμ : 0 < μ) {n : ℕ}
    (hn : 0 < n) (hlo : (n : ℝ) ≤ μ) (hhi : μ ≤ (n : ℝ) + 1) :
    Real.exp (-(1 / μ)) * ((n : ℝ) / Real.exp 1) ^ n ≤ Real.exp (-μ) * μ ^ n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hμ hnr)
  rw [inv_div] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hnr.le
  have hsq : (μ - (n : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hsqdiv := div_le_div_of_nonneg_right hsq hμ.le
  have halg : -μ + (n : ℝ) + (n : ℝ) * (1 - (n : ℝ) / μ) =
      -((μ - (n : ℝ)) ^ 2 / μ) := by field_simp; ring
  have hrel : -(1 / μ) ≤ -μ + (n : ℝ) + (n : ℝ) * Real.log (μ / (n : ℝ)) := by
    calc
      _ ≤ -((μ - (n : ℝ)) ^ 2 / μ) := neg_le_neg hsqdiv
      _ = -μ + (n : ℝ) + (n : ℝ) * (1 - (n : ℝ) / μ) := halg.symm
      _ ≤ _ := by linarith
  rw [Real.log_div hμ.ne' hnr.ne'] at hrel
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow,
    Real.log_div hnr.ne' (Real.exp_pos 1).ne', Real.log_exp]
  nlinarith

theorem poisson_mode_scaled_lower {μ : ℝ} (hμ : 2 ≤ μ) :
    Real.exp (-(1 / μ)) * poissonStirlingCorrection ⌊μ⌋₊ ≤
      Real.sqrt (2 * Real.pi * μ) * poissonWeight μ ⌊μ⌋₊ := by
  have hμ0 : 0 < μ := by linarith
  have hn : 0 < ⌊μ⌋₊ := lt_of_lt_of_le (by decide : 0 < 1)
    (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ μ by norm_num; linarith))
  have hlo := Nat.floor_le hμ0.le
  have hhi := (Nat.lt_floor_add_one μ).le
  have hnum := poisson_numerator_ge_factorial_core hμ0 hn hlo hhi
  have hdiv := div_le_div_of_nonneg_right hnum
    (show 0 ≤ (Nat.factorial ⌊μ⌋₊ : ℝ) by positivity)
  have hmul := mul_le_mul_of_nonneg_left hdiv
    (Real.sqrt_nonneg (2 * Real.pi * (⌊μ⌋₊ : ℝ)))
  calc
    _ ≤ Real.sqrt (2 * Real.pi * (⌊μ⌋₊ : ℝ)) * poissonWeight μ ⌊μ⌋₊ := by
      simpa only [poissonStirlingCorrection, poissonWeight, mul_div_assoc, mul_left_comm] using hmul
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlo (by positivity)))
      (poissonWeight_pos hμ0 _).le

theorem poisson_mode_lower_factor_tendsto :
    Tendsto (fun μ : ℝ => Real.exp (-(1 / μ)) * poissonStirlingCorrection ⌊μ⌋₊)
      atTop (𝓝 1) := by
  have he : Tendsto (fun μ : ℝ => Real.exp (-(1 / μ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun μ : ℝ => μ⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have hn := hinv.neg
    simp only [neg_zero] at hn
    simpa only [one_div, Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hn
  have hs := poissonStirlingCorrection_tendsto.comp (tendsto_nat_floor_atTop (α := ℝ))
  simpa only [mul_one, Function.comp_def] using he.mul hs

theorem poisson_mode_lower_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ : ℝ in atTop,
      (1 - ε) / Real.sqrt (2 * Real.pi * μ) ≤ poissonWeight μ ⌊μ⌋₊ := by
  have hlim := poisson_mode_lower_factor_tendsto
  have hh := hlim.eventually_const_lt (show 1 - ε < (1 : ℝ) by linarith)
  filter_upwards [hh, eventually_ge_atTop (2 : ℝ)] with μ hμ hμ2
  have hroot : 0 < Real.sqrt (2 * Real.pi * μ) := by positivity
  apply (div_le_iff₀ hroot).mpr
  have hbound := hμ.le.trans (poisson_mode_scaled_lower hμ2)
  simpa only [mul_comm] using hbound

theorem poisson_mode_lower_along {μ : ℕ → ℝ} (hμ : Tendsto μ atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop,
      (1 - ε) / Real.sqrt (2 * Real.pi * μ N) ≤ poissonWeight (μ N) ⌊μ N⌋₊ :=
  hμ.eventually (poisson_mode_lower_eventually hε)

end
end LambertDigits.Digits.Foundation.Resonant
