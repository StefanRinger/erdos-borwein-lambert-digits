import LambertDigits.Pisot.Transfer.ActivePoisson

/-!
# The full bit rate of the rounded active pivot blocks

The block length is k + L₀, although k already includes an L₀ contribution.
Every limit uses the class mean μ that was actually chosen.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer

theorem active_k_div_nu_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeK f C hC β Y : ℝ) / activeNu f Y)
      atTop (𝓝 (1 / (2 * Real.log β))) := by
  have hlog : Tendsto (fun Y => Real.logb β (activeT f C hC Y : ℝ) / activeNu f Y)
      atTop (𝓝 (1 / (2 * Real.log β))) := by
    have h := (log_active_t_div_nu_tendsto hC hbound hdiv).div_const (Real.log β)
    have he : (1 / 2 : ℝ) / Real.log β = 1 / (2 * Real.log β) := by ring
    rw [he] at h
    exact h.congr (fun Y => by unfold Real.logb; ring)
  have hceil := LambertDigits.Foundations.Entropy.natCeil_rate (active_nu_tendsto hdiv) hlog (by
    filter_upwards [(active_t_tendsto hC hbound hdiv).eventually_ge_atTop 1] with Y hT
    exact Real.logb_nonneg hβ (by exact_mod_cast hT))
  simpa only [activeK, Nat.cast_add, add_div, add_zero] using
    hceil.add (active_l0_div_nu_tendsto hdiv)

theorem active_block_length_div_nu_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => ((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) / activeNu f Y)
      atTop (𝓝 (1 / (2 * Real.log β))) := by
  simpa only [Nat.cast_add, add_div, add_zero] using
    (active_k_div_nu_tendsto hβ hC hbound hdiv).add (active_l0_div_nu_tendsto hdiv)

theorem active_pivot_gain_div_nu_tendsto {f : ℕ → ℤ} {C : ℝ}
    (hC : 1 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => Real.logb 2 (Real.sqrt (activeModelMass f C hC Y) / 6) / activeNu f Y)
      atTop (𝓝 (1 / (2 * Real.log 2))) := by
  have hconst : Tendsto (fun Y => Real.log (6 : ℝ) / activeNu f Y) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (active_nu_tendsto hdiv)).const_mul (Real.log (6 : ℝ))
  have h := (((log_active_model_mass_ratio_tendsto hC hbound hdiv).div_const 2).sub hconst).div_const
    (Real.log 2)
  have he : (1 / 2 - 0 : ℝ) / Real.log 2 = 1 / (2 * Real.log 2) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [(active_model_mass_tendsto hC hbound hdiv).eventually_gt_atTop 0] with Y hmu
  rw [Real.logb, Real.log_div (Real.sqrt_pos.mpr hmu).ne' (by norm_num : (6 : ℝ) ≠ 0),
    Real.log_sqrt hmu.le]
  change (Real.log (activeModelMass f C hC Y) / activeNu f Y / 2 -
    Real.log (6 : ℝ) / activeNu f Y) / Real.log 2 = _
  ring

/-- Exactly the entropy denominator of the paper, including both L₀ terms. -/
theorem active_block_capacity_div_nu_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) * Real.logb 2 β) /
      activeNu f Y) atTop (𝓝 (1 / (2 * Real.log 2))) := by
  have h := (active_block_length_div_nu_tendsto hβ hC hbound hdiv).mul_const (Real.logb 2 β)
  have he : (1 / (2 * Real.log β)) * Real.logb 2 β = 1 / (2 * Real.log 2) := by
    unfold Real.logb
    field_simp [(Real.log_pos hβ).ne']
  rw [he] at h
  exact h.congr (fun Y => by ring)

/-- The conditioned Poisson atom cap supplies asymptotically the full block
capacity in every real expanding base β>1. -/
theorem active_pivot_gain_rate {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => Real.logb 2 (Real.sqrt (activeModelMass f C hC Y) / 6) /
      (((activeK f C hC β Y + activeL0 f Y : ℕ) : ℝ) * Real.logb 2 β))
      atTop (𝓝 1) := by
  have hc : (1 / (2 * Real.log 2) : ℝ) ≠ 0 := by positivity
  have h := (active_pivot_gain_div_nu_tendsto hC hbound hdiv).div
    (active_block_capacity_div_nu_tendsto hβ hC hbound hdiv) hc
  rw [div_self hc] at h
  apply h.congr'
  filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
  exact div_div_div_cancel_right₀ hnu.ne' _ _

theorem active_l0_div_k_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeL0 f Y : ℝ) / activeK f C hC β Y) atTop (𝓝 0) := by
  have hc : (1 / (2 * Real.log β) : ℝ) ≠ 0 :=
    ne_of_gt (one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hβ)))
  have h := (active_l0_div_nu_tendsto hdiv).div (active_k_div_nu_tendsto hβ hC hbound hdiv) hc
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
  exact div_div_div_cancel_right₀ hnu.ne' _ _

theorem active_nu_div_ell_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => activeNu f Y / (activeEll f Y : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp (active_nu_tendsto hdiv))
  · filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
    exact div_nonneg hnu.le (Nat.cast_nonneg _)
  · filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
    have hceil : activeNu f Y ^ (2 : ℕ) ≤ (activeEll f Y : ℝ) := Nat.le_ceil _
    have hell : (0 : ℝ) < activeEll f Y := (sq_pos_of_pos hnu).trans_le hceil
    change activeNu f Y / (activeEll f Y : ℝ) ≤ (activeNu f Y)⁻¹
    rw [← one_div]
    apply (div_le_div_iff₀ hell hnu).mpr
    nlinarith

theorem active_k_div_ell_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeK f C hC β Y : ℝ) / activeEll f Y) atTop (𝓝 0) := by
  have h := (active_k_div_nu_tendsto hβ hC hbound hdiv).mul (active_nu_div_ell_tendsto hdiv)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [(active_nu_tendsto hdiv).eventually_gt_atTop 0] with Y hnu
  field_simp [hnu.ne']

theorem active_l0_tendsto {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) : Tendsto (activeL0 f) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp (active_nu_tendsto hdiv))

theorem beta_neg_active_l0_tendsto {f : ℕ → ℤ} {β : ℝ}
    (hβ : 1 < β) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => β ^ (-(activeL0 f Y : ℝ))) atTop (𝓝 0) := by
  have hL : Tendsto (fun Y => (activeL0 f Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (active_l0_tendsto hdiv)
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.atTop_mul_const (Real.log_pos hβ))
  exact h.congr (fun Y => by
    simp only [Function.comp_apply, Real.rpow_def_of_pos (by linarith : 0 < β),
      mul_neg, neg_mul, mul_comm])

theorem active_l0_le_k (f : ℕ → ℤ) (C : ℝ) (hC : 1 ≤ C) (β Y : ℝ) :
    activeL0 f Y ≤ activeK f C hC β Y := Nat.le_add_left _ _

/-- The exact ceiling inequality leaves the whole L₀ separation margin. -/
theorem active_t_mul_beta_neg_k_le {f : ℕ → ℤ} {C β Y : ℝ} {hC : 1 ≤ C}
    (hβ : 1 < β) (hT : 0 < activeT f C hC Y) :
    (activeT f C hC Y : ℝ) * β ^ (-(activeK f C hC β Y : ℝ)) ≤
      β ^ (-(activeL0 f Y : ℝ)) := by
  have hβ0 : 0 < β := by linarith
  have hT0 : (0 : ℝ) < activeT f C hC Y := by exact_mod_cast hT
  have hpow : (activeT f C hC Y : ℝ) * β ^ (activeL0 f Y : ℝ) ≤
      β ^ (activeK f C hC β Y : ℝ) := by
    calc
      _ = β ^ Real.logb β (activeT f C hC Y : ℝ) * β ^ (activeL0 f Y : ℝ) := by
        rw [Real.rpow_logb hβ0 (ne_of_gt hβ) hT0]
      _ = β ^ (Real.logb β (activeT f C hC Y : ℝ) + (activeL0 f Y : ℝ)) :=
        (Real.rpow_add hβ0 _ _).symm
      _ ≤ β ^ ((⌈Real.logb β (activeT f C hC Y : ℝ)⌉₊ : ℝ) + (activeL0 f Y : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hβ.le (by
          have h := Nat.le_ceil (Real.logb β (activeT f C hC Y : ℝ))
          linarith)
      _ = _ := by simp only [activeK, Nat.cast_add]
  rw [Real.rpow_neg hβ0.le, Real.rpow_neg hβ0.le]
  have hdiv : (activeT f C hC Y : ℝ) / β ^ (activeK f C hC β Y : ℝ) ≤
      1 / β ^ (activeL0 f Y : ℝ) :=
    (div_le_div_iff₀ (Real.rpow_pos_of_pos hβ0 _) (Real.rpow_pos_of_pos hβ0 _)).mpr
      (by simpa only [one_mul] using hpow)
  simpa only [div_eq_mul_inv, one_mul] using hdiv

theorem beta_neg_active_k_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => β ^ (-(activeK f C hC β Y : ℝ))) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (beta_neg_active_l0_tendsto hβ hdiv)
  · exact Eventually.of_forall (fun _ => (Real.rpow_pos_of_pos (by linarith : 0 < β) _).le)
  · exact Eventually.of_forall (fun Y => Real.rpow_le_rpow_of_exponent_le hβ.le
      (neg_le_neg (by exact_mod_cast active_l0_le_k f C hC β Y)))

theorem active_t_mul_beta_neg_k_tendsto {f : ℕ → ℤ} {C β : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    Tendsto (fun Y => (activeT f C hC Y : ℝ) * β ^ (-(activeK f C hC β Y : ℝ)))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (beta_neg_active_l0_tendsto hβ hdiv)
  · exact Eventually.of_forall (fun _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos (by linarith : 0 < β) _).le)
  · filter_upwards [(active_t_tendsto hC hbound hdiv).eventually_gt_atTop 0] with Y hT
    exact active_t_mul_beta_neg_k_le hβ hT

#print axioms active_pivot_gain_rate
#print axioms active_k_div_ell_tendsto
#print axioms active_t_mul_beta_neg_k_tendsto

end LambertDigits.Pisot.Transfer
