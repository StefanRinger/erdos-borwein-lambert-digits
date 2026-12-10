import LambertDigits.Pairs.FixedGap.ErrorBudgetScales

/-! # The complete relative numerical error budget at every real scale -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the literal stated rate equals ν²/L. -/
theorem relativeErrorRateEq {u : ℝ} (hu : 0 ≤ LambertDigits.Correlation.Interface.lam u) :
    relativeErrorRate u = Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2 / LambertDigits.Collision.L₀ u := by
  change Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2 * LambertDigits.Correlation.Interface.lam u ^ (-(1 / 4 : ℝ)) =
    Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2 / LambertDigits.Correlation.Interface.lam u ^ (1 / 4 : ℝ)
  rw [rpow_neg hu]
  rfl

/-- Paper: lem:sg-progressions (Lemma C.2), all five genuine low-frequency errors have the required relative rate. -/
theorem lowFrequencyErrorBudget (K R D H : ℝ)
    (hK : 0 < K) (hR : 0 < R) (hD : 0 < D) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
      ∀ W : ℕ, (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 →
        (2 * K / LambertDigits.Collision.L₀ u) * (14 / LambertDigits.Correlation.Interface.lam u ^ 5) +
        (R * D * (tailBudget u : ℝ) / LambertDigits.Collision.L₀ u ^ 2) * (1 + (W : ℝ) / u) *
          (centralMass u * (1 + 2 * LambertDigits.Collision.L₀ u) + 8 / LambertDigits.Correlation.Interface.lam u ^ 4) +
        (1 + (W : ℝ) / u) * (8 * (K / LambertDigits.Collision.L₀ u) / LambertDigits.Correlation.Interface.lam u ^ 4) +
        ((modelPeriod u : ℝ) / u) * (K / LambertDigits.Collision.L₀ u) +
        H * LambertDigits.Collision.L₀ u ^ 2 / (modelMean u * sqrt (modelMean u)) ≤
          C * centralMass u * relativeErrorRate u := by
  refine ⟨45 * K + 44 * R * D + H, by positivity, ?_⟩
  filter_upwards [centralMassReciprocalBound, skellamBudgetEventually,
    roundingBudgetEventually, tailBudgetBoundsEventually, modelMeanDeviationEventually,
    lambdaTendstoAtTop.eventually_ge_atTop 1,
    LambertDigits.Collision.L₀_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with u hp hsk hround hw hmean hlam hL hnu hu
  intro W hW
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hmu : 0 < modelMean u := by linarith [hmean.2.2]
  have hnu' : 1 ≤ Real.log (LambertDigits.Correlation.Interface.lam u) := hnu
  have hsmall : 1 / LambertDigits.Correlation.Interface.lam u ^ 4 ≤ centralMass u := by
    apply le_trans _ hp
    apply one_div_le_one_div_of_le hlam0
    simpa only [pow_one] using pow_le_pow_right₀ hlam (by decide : 1 ≤ 4)
  rw [relativeErrorRateEq hlam0.le]
  exact fiveTermBudgetBound hK hR hD hH hL hlam (one_le_pow₀ hnu')
    (centralMassPositive u) hmu (Nat.cast_nonneg _) hw.2
    (div_nonneg (Nat.cast_nonneg _) hu.le) hround.1
    (div_nonneg (Nat.cast_nonneg _) hu.le) (hround.2 W hW) hsmall hsk

/-- Paper: lem:sg-progressions (Lemma C.2), every fixed AS exponential error is absorbed by the same relative rate. -/
theorem highFrequencyErrorBudget {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ u : ℝ in atTop,
      C * exp (-(a * sqrt (LambertDigits.Correlation.Interface.lam u))) ≤ centralMass u * relativeErrorRate u := by
  have hpoly : Tendsto
      (fun u : ℝ => LambertDigits.Correlation.Interface.lam u ^ 2 * exp (-(a * sqrt (LambertDigits.Correlation.Interface.lam u))))
      atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 a ha).comp
      (tendsto_sqrt_atTop.comp lambdaTendstoAtTop)
    apply ht.congr'
    filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop 0] with u hu
    simp only [Function.comp_apply, rpow_ofNat]
    rw [show sqrt (LambertDigits.Correlation.Interface.lam u) ^ 4 = LambertDigits.Correlation.Interface.lam u ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt hu]]
    simp only [neg_mul]
  have hlim := hpoly.const_mul C
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    centralMassReciprocalBound, lambdaTendstoAtTop.eventually_ge_atTop 1,
    LambertDigits.Collision.L₀_tendsto.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1] with u hs hp hlam hL hnu
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hLp : 0 < LambertDigits.Collision.L₀ u := by linarith
  have hLle : LambertDigits.Collision.L₀ u ≤ LambertDigits.Correlation.Interface.lam u :=
    rpow_le_self_of_one_le hlam (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hnu' : 1 ≤ Real.log (LambertDigits.Correlation.Interface.lam u) := hnu
  have hpnu : centralMass u ≤ centralMass u * Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2 :=
    le_mul_of_one_le_right (centralMassPositive u).le (one_le_pow₀ hnu')
  rw [relativeErrorRateEq hlam0.le]
  calc
    C * exp (-(a * sqrt (LambertDigits.Correlation.Interface.lam u))) ≤ 1 / LambertDigits.Correlation.Interface.lam u ^ 2 := by
      apply (le_div_iff₀ (pow_pos hlam0 2)).mpr
      nlinarith only [hs]
    _ ≤ 1 / (LambertDigits.Correlation.Interface.lam u * LambertDigits.Collision.L₀ u) :=
      one_div_le_one_div_of_le (mul_pos hlam0 hLp) (by nlinarith [hLle])
    _ = (1 / LambertDigits.Correlation.Interface.lam u) / LambertDigits.Collision.L₀ u := by ring
    _ ≤ centralMass u / LambertDigits.Collision.L₀ u := div_le_div_of_nonneg_right hp hLp.le
    _ ≤ (centralMass u * Real.log (LambertDigits.Correlation.Interface.lam u) ^ 2) / LambertDigits.Collision.L₀ u :=
      div_le_div_of_nonneg_right hpnu hLp.le
    _ = _ := by ring

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.lowFrequencyErrorBudget
#print axioms LambertDigits.Pairs.FixedGap.highFrequencyErrorBudget
