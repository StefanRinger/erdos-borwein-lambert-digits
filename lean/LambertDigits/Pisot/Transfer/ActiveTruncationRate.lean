import LambertDigits.Pisot.Transfer.ContractingTruncation

/-! # Vanishing of the common-cut error on the active-prime scale -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Pisot.Transfer

/-- The exact active scaling defeats either geometric kernel, even when
the active prime mass diverges arbitrarily slowly. -/
theorem activeGeometricError_tendsto_zero {f : ℕ → ℤ} {r c : ℝ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f)
    (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hcr : c ≤ -Real.log r) :
    Tendsto (fun Y => (activeD f Y : ℝ) * activeMass f Y * r ^ activeH f c Y)
      atTop (𝓝 0) := by
  have hinv := tendsto_inv_atTop_zero.comp (active_mass_tendsto_at_top hdiv)
  apply squeeze_zero' (Eventually.of_forall (fun Y => by
    have hA := active_mass_ge_two f Y
    positivity)) _ hinv
  filter_upwards [eventually_active_d_le_mass hdiv] with Y hD
  have hA0 : 0 < activeMass f Y := lt_of_lt_of_le (by norm_num) (active_mass_ge_two f Y)
  have hceil : 3 * activeNu f Y / c ≤ (activeH f c Y : ℝ) := Nat.le_ceil _
  have hceil' : 3 * activeNu f Y ≤ (activeH f c Y : ℝ) * c :=
    (div_le_iff₀ hc).mp hceil
  have hlog : (activeH f c Y : ℝ) * Real.log r ≤ -3 * activeNu f Y := by
    have hm := mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg (activeH f c Y) :
      (0 : ℝ) ≤ activeH f c Y)
    nlinarith
  have hpow : r ^ activeH f c Y ≤ (activeMass f Y ^ (3 : ℕ))⁻¹ := by
    calc
      _ = Real.exp ((activeH f c Y : ℝ) * Real.log r) := by
        rw [Real.exp_nat_mul, Real.exp_log hr0]
      _ ≤ Real.exp (-3 * activeNu f Y) := Real.exp_le_exp.mpr hlog
      _ = _ := by
        rw [show -3 * activeNu f Y = -(3 * activeNu f Y) by ring, Real.exp_neg]
        congr 1
        change Real.exp ((3 : ℕ) * activeNu f Y) = activeMass f Y ^ (3 : ℕ)
        rw [Real.exp_nat_mul, activeNu, Real.exp_log hA0]
  calc
    _ ≤ (activeMass f Y * activeMass f Y) * (activeMass f Y ^ (3 : ℕ))⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hD hA0.le) hpow
        (pow_nonneg hr0.le _) (mul_nonneg hA0.le hA0.le)
    _ = (activeMass f Y)⁻¹ := by field_simp

def activeTruncationErrorBound (f : ℕ → ℤ) (β C B ρ c Y : ℝ) : ℝ :=
  (LambertDigits.Pisot.Geometry.pisotDegree β : ℝ) *
    (‖LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β‖ *
      ((16 * C * (activeD f Y : ℝ) * activeMass f Y) *
        (β⁻¹) ^ (activeH f c Y + 1) / (1 - β⁻¹) +
       (2 * C * β⁻¹) * natTail
        (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt (β⁻¹)) ^ j) ⌊activeN f Y⌋₊) +
     (16 * C * (activeD f Y : ℝ) * activeMass f Y) * B *
       (ρ ^ (activeH f c Y + 1) / (1 - ρ)))

theorem activeTruncationErrorBound_nonneg (f : ℕ → ℤ)
    {β C B ρ : ℝ} (hβ : 1 < β) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (c Y : ℝ) :
    0 ≤ activeTruncationErrorBound f β C B ρ c Y := by
  have hr0 : 0 < β⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hA0 : 0 ≤ activeMass f Y := le_trans (by norm_num) (active_mass_ge_two f Y)
  have htail : 0 ≤ natTail (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt (β⁻¹)) ^ j)
      ⌊activeN f Y⌋₊ := natTail_nonneg (fun j => by positivity) _
  unfold activeTruncationErrorBound
  positivity

/-- The literal quantitative error bound tends to zero; this is the rate
needed by the already proved shifted-cube M3 estimate. -/
theorem activeTruncationErrorBound_tendsto_zero {f : ℕ → ℤ} {β C B ρ c : ℝ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) (hβ : 1 < β)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hcβ : c ≤ Real.log β) (hcρ : c ≤ -Real.log ρ) :
    Tendsto (activeTruncationErrorBound f β C B ρ c) atTop (𝓝 0) := by
  have hr0 : 0 < β⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hcr : c ≤ -Real.log (β⁻¹) := by simpa only [Real.log_inv, neg_neg] using hcβ
  have hforward := activeGeometricError_tendsto_zero hdiv hr0 hr1 hc hcr
  have hbackward := activeGeometricError_tendsto_zero hdiv hρ0 hρ1 hc hcρ
  have hsqrt : ‖Real.sqrt (β⁻¹)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_lt_sqrt hr0.le hr1
  have htail := (natTail_tendsto_zero (summable_linear_geometric hsqrt)).comp
    (tendsto_nat_floor_atTop.comp (active_n_tendsto hdiv))
  have h := (((hforward.const_mul (16 * C * β⁻¹ / (1 - β⁻¹))).add
    (htail.const_mul (2 * C * β⁻¹))).const_mul
      ‖LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β‖).add
        (hbackward.const_mul (16 * C * B * ρ / (1 - ρ)))
  have hfinal := h.const_mul (LambertDigits.Pisot.Geometry.pisotDegree β : ℝ)
  norm_num only [mul_zero, add_zero] at hfinal
  convert hfinal using 1
  funext Y
  dsimp [activeTruncationErrorBound]
  simp only [pow_succ]
  ring

#print axioms activeGeometricError_tendsto_zero
#print axioms activeTruncationErrorBound_tendsto_zero

end LambertDigits.Pisot.Transfer
