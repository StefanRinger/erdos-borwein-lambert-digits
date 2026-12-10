import LambertDigits.Correlation.Scale.SourceBound
import LambertDigits.Correlation.Scale.LogarithmicIntegrals
import LambertDigits.Foundations.Canonical.Collision.ScalesIntegral

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter
open scoped Classical Topology

namespace LambertDigits.Correlation.Scale

private theorem d_monotone {a b : ℝ} (ha : 1 < a) (hLambda : 0 < lambda a) :
    MonotoneOn LambertDigits.Arithmetic.Model.PaperParameter.D (Set.Icc a b) := by
  intro x hx y _ hxy
  have hx1 := ha.trans_le hx.1
  have hlax : lambda a ≤ lambda x :=
    Real.log_le_log (Real.log_pos ha) (Real.log_le_log (by linarith) hx.1)
  have hlxy : lambda x ≤ lambda y :=
    Real.log_le_log (Real.log_pos hx1) (Real.log_le_log (by linarith) hxy)
  exact Nat.floor_mono (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt
    (Real.log_le_log (hLambda.trans_le hlax) hlxy)))

def smallDilationIntervals (B : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    |∫ Y in Set.Icc (X ^ (3 / 5 : ℝ)) (X ^ (9 / 10 : ℝ)), B Y / Y| ≤ ε * Real.log X

def localBoundedFromOne (G : ℝ → ℝ) : Prop :=
  ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc 1 b, |G u| ≤ C

private theorem fixed_mean_abs_le {G : ℝ → ℝ} {D : ℕ} {Y C : ℝ}
    (hC : 0 ≤ C) (h : ∀ d ∈ Ioc (D / 2) D, |G ((D : ℝ) * Y / d)| ≤ C) :
    |fixedDilationMean G D Y| ≤ C := by
  unfold fixedDilationMean
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Ioc (D / 2) D).card : (0 : ℝ) ≤ _)]
  have hs : |∑ d ∈ Ioc (D / 2) D, G ((D : ℝ) * Y / d)| ≤ (↑(Ioc (D / 2) D).card : ℝ) * C := by
    calc
      _ ≤ ∑ _d ∈ Ioc (D / 2) D, C := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  by_cases hn : (↑(Ioc (D / 2) D).card : ℝ) = 0
  · simpa only [hn, div_zero] using hC
  · exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by field_simp)

theorem dilation_mean_local {G : ℝ → ℝ} (hloc : localBoundedFromOne G) :
    localBoundedFromOne (dilationMean G) := by
  intro b
  obtain ⟨C, hC, hloc⟩ := hloc (2 * b)
  refine ⟨C, hC, fun Y hY => ?_⟩
  rw [dilation_mean_eq_fixed]
  apply fixed_mean_abs_le hC
  intro d hd
  obtain ⟨_, h1, h2⟩ := full_dilation_factor hd
  apply hloc
  rw [mul_div_right_comm]
  exact ⟨hY.1.trans (by simpa using mul_le_mul_of_nonneg_right h1 (by linarith [hY.1])),
    (mul_le_mul_of_nonneg_right h2 (by linarith [hY.1])).trans (by linarith [hY.2])⟩

private theorem fixed_integral_le {G : ℝ → ℝ} (hm : Measurable G)
    (hloc : localBoundedFromOne G) {X U V L : ℝ} {D : ℕ}
    (hU : Real.sqrt X ≤ U) (hU1 : 1 ≤ U) (hUV : U ≤ V) (hV : 2 * V ≤ X)
    (hL : 0 ≤ L) (h : ∀ a b : ℝ, Real.sqrt X ≤ a → a ≤ b → b ≤ X →
      |∫ u in Set.Icc a b, G u / u| ≤ L) :
    |∫ y in U..V, fixedDilationMean G D y / y| ≤ L := by
  obtain ⟨C, hC, hloc⟩ := hloc X
  have hbound (d : ℕ) (hd : d ∈ Ioc (D / 2) D) (y : ℝ) (hy : y ∈ Set.Icc U V) :
      (D : ℝ) * y / d ∈ Set.Icc 1 X := by
    obtain ⟨_, h1, h2⟩ := full_dilation_factor hd
    have hy0 : 0 ≤ y := by linarith [hy.1]
    rw [mul_div_right_comm]
    exact ⟨(hU1.trans hy.1).trans (by simpa using mul_le_mul_of_nonneg_right h1 hy0),
      (mul_le_mul_of_nonneg_right h2 hy0).trans (le_trans (by linarith [hy.2]) hV)⟩
  have hi (d : ℕ) (hd : d ∈ Ioc (D / 2) D) :
      IntervalIntegrable (fun y => G ((D : ℝ) * y / d) / y) volume U V := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hUV).mpr
    exact weighted_integrable_on_of_local_bound
      (hm.comp ((measurable_const.mul measurable_id).div_const _)) hU1 hC
      (fun y hy => hloc _ (hbound d hd y hy))
  unfold fixedDilationMean
  have heq (y : ℝ) :
      (∑ d ∈ Ioc (D / 2) D, G ((D : ℝ) * y / d)) / (Ioc (D / 2) D).card / y =
        (∑ d ∈ Ioc (D / 2) D, G ((D : ℝ) * y / d) / y) / (Ioc (D / 2) D).card := by
    rw [div_right_comm, sum_div]
  simp_rw [heq]
  rw [intervalIntegral.integral_div _ (fun y => ∑ d ∈ Ioc (D / 2) D, G ((D : ℝ) * y / d) / y),
    intervalIntegral.integral_finsetSum (fun d hd => hi d hd),
    abs_div, abs_of_nonneg (Nat.cast_nonneg (Ioc (D / 2) D).card : (0 : ℝ) ≤ _)]
  have hterm (d : ℕ) (hd : d ∈ Ioc (D / 2) D) :
      |∫ y in U..V, G ((D : ℝ) * y / d) / y| ≤ L := by
    obtain ⟨_, hc, hc2⟩ := full_dilation_factor hd
    have hc0 : 0 < (D : ℝ) / d := zero_lt_one.trans_le hc
    have hU0 : 0 ≤ U := by linarith
    have hV0 : 0 ≤ V := by linarith
    simp_rw [mul_div_right_comm (D : ℝ)]
    rw [integral_log_mul G hc0, intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hUV hc0.le),
      ← integral_Icc_eq_integral_Ioc]
    exact h _ _ (hU.trans (by simpa using mul_le_mul_of_nonneg_right hc hU0))
      (mul_le_mul_of_nonneg_left hUV hc0.le) ((mul_le_mul_of_nonneg_right hc2 hV0).trans hV)
  have hs : |∑ d ∈ Ioc (D / 2) D, ∫ y in U..V, G ((D : ℝ) * y / d) / y| ≤
      (↑(Ioc (D / 2) D).card : ℝ) * L := by
    calc
      _ ≤ ∑ _d ∈ Ioc (D / 2) D, L := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  by_cases hn : (↑(Ioc (D / 2) D).card : ℝ) = 0
  · simpa only [hn, div_zero] using hL
  · exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by field_simp)

theorem small_dilation_intervals {G : ℝ → ℝ} (hm : Measurable G)
    (hloc : localBoundedFromOne G) (hG : smallSourceIntervals G) :
    smallDilationIntervals (dilationMean G) := by
  intro ε hε
  filter_upwards [hG (ε / 2) (by positivity), paperD_two_values, paper_transfer_window,
    eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_gt_atTop (1 - Real.log (3 / 5 : ℝ))]
      with X hG ⟨D₀, hD⟩ hwin hX hlam
  let a := X ^ (3 / 5 : ℝ)
  let b := X ^ (9 / 10 : ℝ)
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have ha : 1 < a := Real.one_lt_rpow hX (by norm_num)
  have hal : 0 < lambda a := by
    change 0 < LambertDigits.Arithmetic.Model.PaperParameter.lambda (X ^ (3 / 5 : ℝ))
    rw [paperLambda_rpow hX (by norm_num)]
    linarith
  obtain ⟨c, hc, hleft, hright⟩ := separation_point hab (d_monotone ha hal) hD
  obtain ⟨C, hC, hbound⟩ := dilation_mean_local hloc b
  have hi : IntervalIntegrable (fun y => dilationMean G y / y) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact weighted_integrable_on_of_local_bound (measurable_dilation_mean hm) ha.le hC
      (fun y hy => hbound _ ⟨ha.le.trans hy.1, hy.2⟩)
  have h₁ : (∫ y in a..c, dilationMean G y / y) =
      ∫ y in a..c, fixedDilationMean G D₀ y / y := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc.1
    intro y hy
    change dilationMean G y / y = fixedDilationMean G D₀ y / y
    rw [dilation_mean_eq_fixed, hleft y hy]
  have h₂ : (∫ y in c..b, dilationMean G y / y) =
      ∫ y in c..b, fixedDilationMean G (D₀ + 1) y / y := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc.2
    intro y hy
    change dilationMean G y / y = fixedDilationMean G (D₀ + 1) y / y
    rw [dilation_mean_eq_fixed, hright y hy]
  have hL : 0 ≤ (ε / 2) * Real.log X := mul_nonneg (by positivity) (Real.log_pos hX).le
  have hi₁ : IntervalIntegrable (fun y => dilationMean G y / y) volume a c := by
    apply hi.mono_set
    rw [Set.uIcc_of_le hc.1, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc le_rfl hc.2
  have hi₂ : IntervalIntegrable (fun y => dilationMean G y / y) volume c b := by
    apply hi.mono_set
    rw [Set.uIcc_of_le hc.2, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc hc.1 le_rfl
  change |∫ y in Set.Icc a b, dilationMean G y / y| ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, h₁, h₂]
  have hcX : 2 * c ≤ X := (mul_le_mul_of_nonneg_left hc.2 (by norm_num)).trans hwin.2.2.2
  exact (abs_add_le _ _).trans (by
    have hl := fixed_integral_le hm hloc (D := D₀) hwin.2.2.1 ha.le hc.1 hcX hL hG
    have hr := fixed_integral_le hm hloc (D := D₀ + 1) (hwin.2.2.1.trans hc.1)
      (ha.le.trans hc.1) hc.2 hwin.2.2.2 hL hG
    linarith)

#check @smallDilationIntervals
#check @localBoundedFromOne
#check @dilation_mean_local
#check @small_dilation_intervals
#print axioms smallDilationIntervals
#print axioms localBoundedFromOne
#print axioms dilation_mean_local
#print axioms small_dilation_intervals
#print axioms d_monotone
#print axioms fixed_mean_abs_le
#print axioms fixed_integral_le
end LambertDigits.Correlation.Scale
