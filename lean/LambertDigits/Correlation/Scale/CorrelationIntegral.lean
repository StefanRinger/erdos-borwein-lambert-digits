import LambertDigits.Correlation.Logarithmic.SignedDilation
import LambertDigits.Collision.FrequencyRates

noncomputable section
open Filter MeasureTheory LambertDigits.Collision
open scoped Topology

namespace LambertDigits.Correlation.Scale

private theorem lambda_in_window {X V : ℝ} (hX : 1 < Real.sqrt X)
    (hV : Real.sqrt X ≤ V) (hVX : V ≤ X) :
    lambda X - Real.log 2 ≤ lambda V ∧ lambda V ≤ lambda X := by
  have h1 : 1 < V := hX.trans_le hV
  have h2 : 1 < X := h1.trans_le hVX
  have hlog := Real.log_pos h2
  have heq : lambda (Real.sqrt X) = lambda X - Real.log 2 := by
    unfold lambda
    rw [Real.log_sqrt (by positivity), Real.log_div hlog.ne' two_ne_zero]
  constructor
  · rw [← heq]
    exact Real.log_le_log (Real.log_pos hX) (Real.log_le_log (by linarith) hV)
  · exact Real.log_le_log (Real.log_pos h1) (Real.log_le_log (by linarith) hVX)

private theorem half_frequency_distance {l m θ : ℝ} (hl : 0 < l) (hm : l / 2 ≤ m)
    (hθ : distanceOfIntegers (l ^ (-1 / 4 : ℝ)) θ) :
    distanceOfIntegers ((1 / 2 : ℝ) * m ^ (-1 / 4 : ℝ)) θ := by
  have hpos : 0 < l / 2 := by positivity
  have h1 := Real.rpow_le_rpow_of_nonpos hpos hm (by norm_num : (-1 / 4 : ℝ) ≤ 0)
  have heq : (l / 2) ^ (-1 / 4 : ℝ) = l ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow hl.le (by positivity),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [heq] at h1
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hl.le (-1 / 4 : ℝ))
  intro k
  linarith [hθ k]

/-- H* implies the signed bound on every subinterval of the square-root window. -/
theorem signed_correlation_integral (hH : LambertDigits.Correlation.Logarithmic.hStar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ U V : ℝ, Real.sqrt X ≤ U → U ≤ V → V ≤ X →
      ∀ (g₁ g₂ : ℕ → ℂ) (θ : ℝ),
        OneBoundedMultiplicative g₁ → OneBoundedMultiplicative g₂ →
        (∀ p : ℕ, p.Prime → 2 < p → g₁ p = ePhase θ ∧ g₂ p = ePhase (-θ)) →
        distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
        ∀ h : ℕ, 1 ≤ h → h ≤ H X →
          ‖∫ u in Set.Icc U V,
            LambertDigits.Correlation.Logarithmic.dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)‖ ≤
            (ε / (lambda X) ^ 2) * Real.log X := by
  obtain ⟨Z₀, _, hHS⟩ := hH 1 le_rfl (ε / 12) (by positivity)
  have hdec : Tendsto (fun X => (lambda X) ^ 2 * Real.exp (-lambda X)) atTop (𝓝 0) := by
    have hl := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)
    convert hl.comp lambda_tendsto using 1
    funext X
    rw [Function.comp_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, neg_one_mul]
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop Z₀),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    lambda_tendsto.eventually_ge_atTop 10,
    hdec.eventually (ge_mem_nhds (show 0 < ε / 15 by positivity))] with X hZ hX hl hdec
  intro U V hU hUV hVX g₁ g₂ θ hg₁ hg₂ hp hθ h hh hhH
  have hX1 : 1 < X := hX.trans_le (hU.trans (hUV.trans hVX))
  have hlogX := Real.log_pos hX1
  have hlpos : 0 < lambda X := by linarith
  have hLambda (W : ℝ) (hW : Real.sqrt X ≤ W) (hWX : W ≤ X) :
      3 * lambda X / 4 ≤ lambda W := by
    linarith [(lambda_in_window hX hW hWX).1,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm (W : ℝ) (hW : Real.sqrt X ≤ W) (hWX : W ≤ X) :
      ‖(Real.log W : ℂ) * LambertDigits.Correlation.Logarithmic.logCorrelation g₁ g₂ h W‖ ≤
        ((ε / 3) / (lambda X) ^ 2) * Real.log X := by
    have hW1 := hX.trans_le hW
    have hLambdaW := hLambda W hW hWX
    have hLambdapos : 0 < lambda W := by linarith
    have hhalf : lambda X / 2 ≤ lambda W := by linarith
    have hhh : h ≤ ⌈2 * (lambda W) ^ 2⌉₊ := hhH.trans (Nat.ceil_mono (by
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * lambda X / 4) hLambdaW 2
      nlinarith only [hs, sq_nonneg (lambda X)]))
    have hpW : LambertDigits.Correlation.Logarithmic.purePrimeValuePair 1 W g₁ g₂ θ := by
      refine ⟨hg₁, hg₂, fun p hprime hlo _ => hp p hprime ?_⟩
      rw [Real.rpow_one] at hlo
      exact_mod_cast (show (2 : ℝ) < (p : ℝ) by linarith)
    have hc := hHS W (hZ.trans hW) g₁ g₂ θ hpW
      (half_frequency_distance hlpos hhalf hθ) h hh hhh
    have hc' : ‖LambertDigits.Correlation.Logarithmic.logCorrelation g₁ g₂ h W‖ ≤ (ε / 3) / (lambda X) ^ 2 := by
      apply hc.trans
      rw [div_le_div_iff₀ (pow_pos hLambdapos 2) (pow_pos hlpos 2)]
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ lambda X / 2) hhalf 2
      nlinarith only [mul_le_mul_of_nonneg_left hs hε.le]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_pos hW1).le, mul_comm]
    exact mul_le_mul hc' (Real.log_le_log (by linarith) hWX) (Real.log_pos hW1).le (by positivity)
  have hUterm := hterm U hU (hUV.trans hVX)
  have hVterm := hterm V (hU.trans hUV) hVX
  have hfub := LambertDigits.Correlation.Logarithmic.norm_dyadic_integral_sub_log_correlation_diff_le
    g₁ g₂ hg₁.1 hg₂.1 h (hX.trans_le hU) hUV
  have herr : (5 : ℝ) ≤ ((ε / 3) / (lambda X) ^ 2) * Real.log X := by
    have heq : Real.log X = Real.exp (lambda X) := (Real.exp_log hlogX).symm
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hlpos 2)).mpr
    have ht := mul_le_mul_of_nonneg_right hdec (Real.exp_pos (lambda X)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← heq] at ht
    linarith
  let T := ∫ u in Set.Icc U V,
    LambertDigits.Correlation.Logarithmic.dyadicMean (fun n => g₂ n * g₁ (n + h)) u / (u : ℂ)
  let A := (Real.log V : ℂ) * LambertDigits.Correlation.Logarithmic.logCorrelation g₁ g₂ h V
  let B := (Real.log U : ℂ) * LambertDigits.Correlation.Logarithmic.logCorrelation g₁ g₂ h U
  have hh₁ : ‖T‖ ≤ ‖T - (A - B)‖ + ‖A - B‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T - (A - B)) (A - B)
  have hh₂ := norm_sub_le A B
  change ‖T - (A - B)‖ ≤ _ at hfub
  change ‖A‖ ≤ _ at hVterm
  change ‖B‖ ≤ _ at hUterm
  change ‖T‖ ≤ _
  linarith only [hh₁, hh₂, hfub, hVterm, hUterm, herr,
    show (ε / (lambda X) ^ 2) * Real.log X =
      3 * (((ε / 3) / (lambda X) ^ 2) * Real.log X) by ring]

#check @signed_correlation_integral
#print axioms signed_correlation_integral
#print axioms lambda_in_window
#print axioms half_frequency_distance
end LambertDigits.Correlation.Scale
