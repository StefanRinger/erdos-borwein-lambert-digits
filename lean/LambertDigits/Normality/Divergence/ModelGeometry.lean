import LambertDigits.Normality.Divergence.ExponentialGeometry

/-! Numerical hypotheses of the independent count model on the actual active scale. -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.MStarDataDiv
variable {a : ℕ}

/-- Paper: lem:model (Lemma F.6), number of actual read offsets. -/
def countDimension (d : MStarDataDiv a) (B Y : ℕ) : ℕ :=
  d.dilationNat Y * (d.truncationLengthNat B Y + 1) + 1

/-- Paper: par:orders, dilation is eventually at most
    one quarter of the actual active scale.
-/
theorem eventually_dilationNat_le_quarter_scale (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      (d.dilationNat Y : ℝ) ≤ d.activeScale (Y : ℝ) / 4 := by
  have hlim : Tendsto (fun Y : ℕ => d.activeNu (Y : ℝ)) atTop atTop :=
    d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 16] with Y hnu
  have hnu0 : 0 ≤ d.activeNu (Y : ℝ) := by linarith
  have hs : Real.sqrt (d.activeNu (Y : ℝ)) ≤ d.activeNu (Y : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hnu) hnu0]
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h
    exact h
  calc
    (d.dilationNat Y : ℝ) ≤ Real.exp (Real.sqrt (d.activeNu (Y : ℝ))) :=
      Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (d.activeNu (Y : ℝ) - Real.log 4) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = d.activeScale (Y : ℝ) / 4 := by
      rw [Real.exp_sub, d.activeNu_eq, Real.exp_log (d.activeScale_pos (Y : ℝ)),
        Real.exp_log (by norm_num : (0 : ℝ) < 4)]

/-- Paper: lem:model (Lemma F.6), the whole actual count vector has
    cubic dimension in A(Y), including its final endpoint. -/
theorem eventually_countDimension_le_cube (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      (d.countDimension B Y : ℝ) ≤ d.activeScale (Y : ℝ) ^ (3 : ℕ) := by
  filter_upwards [d.eventually_dilationNat_le_quarter_scale,
    d.eventually_truncationLengthNat_sq_bound hB] with Y hD hJ
  have hA := d.activeScale_ge_two (Y : ℝ)
  have hmul := mul_le_mul hD hJ
    (by positivity : 0 ≤ (d.truncationLengthNat B Y : ℝ) + 1)
    (by positivity : 0 ≤ d.activeScale (Y : ℝ) / 4)
  have hp : (2 : ℝ) ≤ d.activeScale (Y : ℝ) ^ (3 : ℕ) := by
    nlinarith [sq_nonneg (d.activeScale (Y : ℝ) - 2)]
  unfold countDimension
  push_cast
  nlinarith

/-- Paper: lem:model (Lemma F.6), the active scale is below the
    full-prime double logarithm of the actual sample size. -/
theorem eventually_activeScale_le_loglog_sampleSize (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop,
      d.activeScale (Y : ℝ) ≤ 2 * Real.log (Real.log (d.activeSampleSizeNat Y : ℝ)) := by
  filter_upwards [d.eventually_activeScale_nat_le_loglog,
    eventually_gt_atTop (1 : ℕ)] with Y hA hY
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast hY
  have hYN : (Y : ℝ) ≤ (d.activeSampleSizeNat Y : ℝ) := by
    rw [activeSampleSizeNat_cast]
    exact LambertDigits.Pisot.Transfer.y_le_active_n (primeIndicator d.P₀) (Nat.cast_nonneg Y)
  have hl := Real.log_le_log (lt_trans zero_lt_one hY1) hYN
  have hll := Real.log_le_log (Real.log_pos hY1) hl
  change d.activeScale (Y : ℝ) ≤ 2 * Real.log (Real.log (Y : ℝ)) at hA
  linarith

/-- Paper: lem:model (Lemma F.6), the exact active prime window
    satisfies all arithmetic hypotheses, including coprimality with Q. -/
theorem eventually_activePrime_model_conditions (d : MStarDataDiv a) :
    ∀ᶠ Y : ℕ in atTop, ∀ p ∈ d.activeWindowPrimes (Y : ℝ),
      p.Prime ∧ d.activeScale (Y : ℝ) ^ (12 : ℕ) < (p : ℝ) ∧
        (p : ℝ) ≤ (d.activeSampleSizeNat Y : ℝ) ^
          ((d.activeScale (Y : ℝ) ^ (4 : ℕ))⁻¹) ∧ p.Coprime (d.modulusNat Y) := by
  filter_upwards [d.eventually_activeWindowPrimes_gt_dilation] with Y hD
  intro p hp
  obtain ⟨hpp, hpP, hlow, hupp⟩ := (d.mem_activeWindowPrimes_nat Y p).mp hp
  exact ⟨hpp, hlow, hupp,
    (LambertDigits.Digits.Foundation.EntropyTransfer.dilationCRTModulus_coprime_large_prime hpp (hD p hp)).symm⟩

set_option pp.fullNames true
#check @eventually_dilationNat_le_quarter_scale
#print axioms eventually_dilationNat_le_quarter_scale
#check @eventually_countDimension_le_cube
#print axioms eventually_countDimension_le_cube
#check @eventually_activeScale_le_loglog_sampleSize
#print axioms eventually_activeScale_le_loglog_sampleSize
#check @eventually_activePrime_model_conditions
#print axioms eventually_activePrime_model_conditions
end LambertDigits.Normality.Divergence.MStarDataDiv
