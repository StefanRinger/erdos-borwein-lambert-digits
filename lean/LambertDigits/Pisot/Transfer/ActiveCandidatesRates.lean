import LambertDigits.Pisot.Transfer.ActiveCandidates

/-! # Full block density, actual roughness, and Poisson loss -/

noncomputable section
open Finset Filter LambertDigits.Foundations.Entropy
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

theorem active_l0_div_ell_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeL0 f Y : ℝ) / activeEll f Y) atTop (𝓝 0) := by
  have hh := (active_l0_div_nu_tendsto hdiv).mul (active_nu_div_ell_tendsto hdiv)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
  field_simp [hnu.ne']

theorem eventually_active_boundaries_fit {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, 2 * activeK f C hC β Y ≤ activeEll f Y := by
  have hr := (active_k_div_ell_tendsto hβ hC hbound hdiv).const_mul 2
  simp only [mul_zero] at hr
  filter_upwards [hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (active_ell_tendsto hdiv).eventually_gt_atTop 0] with Y hratio hell
  have he : (0 : ℝ) < activeEll f Y := by exact_mod_cast hell
  have hsmall : 2 * (activeK f C hC β Y : ℝ) < (activeEll f Y : ℝ) := by
    apply (div_lt_one he).mp
    simpa only [mul_div_assoc] using hratio
  exact_mod_cast hsmall.le

theorem active_block_count_eq_full_blocks (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ) :
    activeBlockCount f C hC β Y =
      fullBlocks (2 * activeK f C hC β Y - activeL0 f Y)
        (activeK f C hC β Y) (activeL0 f Y) (activeEll f Y) := by
  have hLk := active_l0_le_k f C hC β Y
  unfold activeBlockCount fullBlocks
  congr 1
  omega

theorem active_block_density_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeBlockCount f C hC β Y : ℝ) *
      ((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) / activeEll f Y) atTop (𝓝 1) := by
  have herr : Tendsto (fun Y => (3 * (activeK f C hC β Y : ℝ) + activeL0 f Y) /
      activeEll f Y) atTop (𝓝 0) := by
    have hh := ((active_k_div_ell_tendsto hβ hC hbound hdiv).const_mul 3).add
      (active_l0_div_ell_tendsto hdiv)
    simp only [mul_zero, add_zero] at hh
    exact hh.congr (fun Y => by ring)
  have hd : Tendsto (fun Y => 1 - (activeBlockCount f C hC β Y : ℝ) *
      ((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) / activeEll f Y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ herr
    · filter_upwards [eventually_active_boundaries_fit hβ hC hbound hdiv,
        (active_ell_tendsto hdiv).eventually_gt_atTop 0,
        (active_l0_tendsto hdiv).eventually_gt_atTop 0] with Y hfit hell hL
      rw [active_block_count_eq_full_blocks]
      have hLk := active_l0_le_k f C hC β Y
      exact (full_blocks_rate_bounds hell (by omega) (by omega)).1
    · filter_upwards [eventually_active_boundaries_fit hβ hC hbound hdiv,
        (active_ell_tendsto hdiv).eventually_gt_atTop 0,
        (active_l0_tendsto hdiv).eventually_gt_atTop 0] with Y hfit hell hL
      rw [active_block_count_eq_full_blocks]
      have hLk := active_l0_le_k f C hC β Y
      have hh := (full_blocks_rate_bounds hell (show 0 < activeK f C hC β Y + activeL0 f Y by omega)
        (show 2 * activeK f C hC β Y - activeL0 f Y + activeL0 f Y ≤ activeEll f Y by omega)).2
      have he : 2 * activeK f C hC β Y - activeL0 f Y + activeL0 f Y +
          activeK f C hC β Y + activeL0 f Y = 3 * activeK f C hC β Y + activeL0 f Y := by omega
      rw [he] at hh
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hh
  simpa only [sub_zero, sub_sub_cancel] using hd.const_sub 1

theorem active_roughness_exception_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => 1 / ((activeL0 f Y : ℝ) * Roughness.rho (frameworkPrimes (activeD f Y))))
      atTop (𝓝 0) := by
  have hX := Real.tendsto_exp_atTop.comp
    (Real.tendsto_exp_atTop.comp (active_mass_tendsto_at_top hdiv))
  have hh := LambertDigits.Foundations.Entropy.ExampleParameters.roughness_exception_tendsto.comp hX
  simpa only [LambertDigits.Foundations.Entropy.ExampleParameters.L0, LambertDigits.Foundations.Entropy.ExampleParameters.nu,
    LambertDigits.Foundations.Entropy.ExampleParameters.D, LambertDigits.Arithmetic.Model.PaperParameter.D, LambertDigits.Arithmetic.Model.PaperParameter.nu,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda, Real.log_exp, activeL0, activeNu, activeD,
    Function.comp_def] using hh

theorem active_poisson_nu_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activePoissonNu f C hC) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (active_nu_tendsto hdiv)
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_gt_atTop 0] with Y hmu
  exact active_poisson_nu_ge_nu hmu

theorem active_central_exception_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => 1 / activePoissonNu f C hC Y ^ (2 : ℕ)) atTop (𝓝 0) := by
  simpa only [one_div, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (active_poisson_nu_tendsto hC hbound hdiv)).pow 2

/-- The complete lower gain rate, with both actual discard probabilities. -/
def activeGainRate (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ) : ℝ :=
  ((activeBlockCount f C hC β Y : ℝ) *
      ((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) / activeEll f Y) *
    (1 - 1 / ((activeL0 f Y : ℝ) * Roughness.rho (frameworkPrimes (activeD f Y)))) *
    (1 - 1 / activePoissonNu f C hC Y ^ (2 : ℕ)) *
    (Real.logb 2 (Real.sqrt (activeModelMass f C hC Y) / 6) /
      (((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) * Real.logb 2 β))

theorem active_gain_rate_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (activeGainRate f C hC β) atTop (𝓝 1) := by
  have hh := (((active_block_density_tendsto hβ hC hbound hdiv).mul
    ((active_roughness_exception_tendsto hdiv).const_sub 1)).mul
    ((active_central_exception_tendsto hC hbound hdiv).const_sub 1)).mul
    (active_pivot_gain_rate hβ hC hbound hdiv)
  unfold activeGainRate
  simpa only [sub_zero, one_mul] using hh

#print axioms active_block_density_tendsto
#print axioms active_gain_rate_tendsto

end LambertDigits.Pisot.Transfer
