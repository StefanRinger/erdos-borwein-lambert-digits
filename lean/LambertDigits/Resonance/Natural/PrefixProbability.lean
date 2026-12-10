import LambertDigits.Digits.Laws.ScalesNormality
import LambertDigits.Poisson.Hits.MomentsVectorMass
import LambertDigits.Correlation.Natural.Prefix

/-! # Actual prefix probability measures from all-scale characteristic limits

The sums retain the positive-index prefix and its actual cardinality.
-/

noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Resonance.Natural

/-- Paper: thm:binhit (Theorem 3.8), the bounded half-scale reconstruction adapter.
-/
theorem complex_tendsto_zero_of_half_difference (f : ℝ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ᶠ X in atTop, ‖f X‖ ≤ C)
    (hd : Tendsto (fun X : ℝ => f X - (1 / 2 : ℂ) * f ((1 / 2 : ℝ) * X))
      atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hr : Tendsto (fun X => (f X).re) atTop (𝓝 0) := by
    apply LambertDigits.Digits.Laws.tendsto_zero_of_geometric_difference _ hC
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    · filter_upwards [hf] with X hX
      exact (Complex.abs_re_le_norm (f X)).trans hX
    · have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp hd
      simpa [Function.comp_def, Complex.mul_re] using h
  have hi : Tendsto (fun X => (f X).im) atTop (𝓝 0) := by
    apply LambertDigits.Digits.Laws.tendsto_zero_of_geometric_difference _ hC
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    · filter_upwards [hf] with X hX
      exact (Complex.abs_im_le_norm (f X)).trans hX
    · have h := (Complex.continuous_im.tendsto (0 : ℂ)).comp hd
      simpa [Function.comp_def, Complex.mul_im] using h
  have h := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hr).add
    (((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hi).mul_const Complex.I)
  simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, zero_add,
    Complex.re_add_im] using h

/-- Paper: thm:binhit (Theorem 3.8), the bound for a one-bounded prefix test.
-/
theorem norm_cesaroMeanReal_le_one (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {X : ℝ} (hX : 0 < X) : ‖LambertDigits.Digits.Laws.cesaroMeanReal f X‖ ≤ 1 := by
  rw [LambertDigits.Digits.Laws.cesaroMeanReal, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hX]
  apply (div_le_one hX).mpr
  calc
    ‖∑ n ∈ Icc 1 ⌊X⌋₊, f n‖ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 ⌊X⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => hf n)
    _ = (⌊X⌋₊ : ℝ) := by simp
    _ ≤ X := Nat.floor_le hX.le

/-- Paper: thm:binhit (Theorem 3.8), bounded all-scale to prefix transfer.
-/
theorem cesaroMeanReal_tendsto_of_scaleMean (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {c : ℂ}
    (h : Tendsto (LambertDigits.Digits.Laws.scaleMean f) atTop (𝓝 c)) :
    Tendsto (LambertDigits.Digits.Laws.cesaroMeanReal f) atTop (𝓝 c) := by
  let b : ℝ → ℂ := fun X => LambertDigits.Digits.Laws.cesaroMeanReal f X - c
  have hb : ∀ᶠ X in atTop, ‖b X‖ ≤ 1 + ‖c‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_cesaroMeanReal_le_one f hf hX) le_rfl)
  have hs : Tendsto (fun X : ℝ => (1 / 2 : ℝ) * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hd0 := ((h.comp hs).sub_const c).const_mul (1 / 2 : ℂ)
  have hd : Tendsto (fun X : ℝ => b X - (1 / 2 : ℂ) * b ((1 / 2 : ℝ) * X))
      atTop (𝓝 0) := by
    have hd0' : Tendsto (fun X : ℝ => (1 / 2 : ℂ) *
        (LambertDigits.Digits.Laws.scaleMean f ((1 / 2 : ℝ) * X) - c)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero, Function.comp_apply] using hd0
    apply hd0'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have he := LambertDigits.Digits.Laws.scaleMean_eq_cesaroMeanReal f
      (show 0 < (1 / 2 : ℝ) * X by positivity)
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * X) = X by ring] at he
    rw [he]
    dsimp only [b]
    ring
  have hz := complex_tendsto_zero_of_half_difference b
    (C := 1 + ‖c‖) (by positivity) hb hd
  simpa only [b, sub_add_cancel, zero_add] using hz.add_const c

/-- Paper: thm:binhit (Theorem 3.8). Cardinality-normalized positive prefixes have the same limit as their
real-endpoint means. The floor denominator is retained exactly.
-/
theorem finitePrefixMean_tendsto_of_cesaroMeanReal (f : ℕ → ℂ) {c : ℂ}
    (h : Tendsto (LambertDigits.Digits.Laws.cesaroMeanReal f) atTop (𝓝 c)) :
    Tendsto (fun X : ℝ => LambertDigits.Poisson.Hits.meanFinC (Icc 1 ⌊X⌋₊) f) atTop (𝓝 c) := by
  have hr : Tendsto (fun X : ℝ => ((⌊X⌋₊ : ℝ) / X : ℝ)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hrC := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hr
  have hh := h.div hrC (by simp : ((1 : ℝ) : ℂ) ≠ 0)
  simp only [Complex.ofReal_one, div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hX0 : X ≠ 0 := by linarith
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX0
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hnC : (⌊X⌋₊ : ℂ) ≠ 0 := by exact_mod_cast (show ⌊X⌋₊ ≠ 0 by omega)
  change LambertDigits.Digits.Laws.cesaroMeanReal f X /
    (((⌊X⌋₊ : ℝ) / X : ℝ) : ℂ) = LambertDigits.Poisson.Hits.meanFinC (Icc 1 ⌊X⌋₊) f
  simp only [LambertDigits.Digits.Laws.cesaroMeanReal,
    LambertDigits.Poisson.Hits.meanFinC, Nat.card_Icc, Nat.add_sub_cancel,
    Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

/-- Paper: thm:binhit (Theorem 3.8), the actual uniform positive-prefix law.
-/
def prefixVectorDistribution {r : ℕ} (a : ℕ → Fin r → ℕ) (X : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin r)) :=
  if hX : 1 ≤ X then
    LambertDigits.Poisson.Hits.finsetVectorDistribution (Icc 1 ⌊X⌋₊)
      (Finset.nonempty_Icc.mpr (Nat.le_floor (by simpa using hX))) a
  else LambertDigits.Poisson.Hits.finsetVectorDistribution {0} (singleton_nonempty 0) a

/-- Paper: thm:binhit (Theorem 3.8), natural prefix measure adapter.
-/
theorem prefixVectorDistribution_tendsto_of_characteristics
    {r : ℕ} (a : ℕ → Fin r → ℕ) (mu : Fin r → ℝ≥0)
    (hchar : ∀ theta : Fin r → ℝ,
      Tendsto (LambertDigits.Digits.Laws.scaleMean
        (fun n => LambertDigits.Poisson.Hits.windowVectorTest theta (a n))) atTop
        (𝓝 (LambertDigits.Poisson.Hits.poissonVectorCF mu theta))) :
    Tendsto (prefixVectorDistribution a) atTop
      (𝓝 (LambertDigits.Probability.poissonVectorDistribution mu)) := by
  apply LambertDigits.Poisson.Hits.vector_weak_of_characteristic _ mu
  intro theta
  have hc := cesaroMeanReal_tendsto_of_scaleMean
    (fun n => LambertDigits.Poisson.Hits.windowVectorTest (fun j => theta j) (a n))
    (fun n => (LambertDigits.Poisson.Hits.norm_window_vector_test _ _).le)
    (hchar (fun j => theta j))
  have hp := finitePrefixMean_tendsto_of_cesaroMeanReal _ hc
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  rw [prefixVectorDistribution, dif_pos hX,
    LambertDigits.Poisson.Hits.finset_vector_distribution_char_fun]

/-- Paper: thm:binhit (Theorem 3.8), complete pattern probabilities at
every positive prefix, with the original real denominator.
-/
theorem naturalFrequency_of_indicator_scales (P : ℕ → Prop) (a : ℝ)
    (h : Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if P m then 1 else 0)) atTop (𝓝 a)) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal P) atTop (𝓝 a) := by
  apply LambertDigits.Correlation.Natural.natFrequencyReal_tendsto_of_dyadic P a
  change Tendsto (fun Y : ℝ =>
    (∑ n ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, if P n then (1 : ℝ) else 0) / Y)
    atTop (𝓝 a) at h
  simpa only [LambertDigits.Digits.Laws.realScaleMean, LambertDigits.Arithmetic.Model.dyadicCount,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero] using h

#print axioms complex_tendsto_zero_of_half_difference
#print axioms norm_cesaroMeanReal_le_one
#print axioms cesaroMeanReal_tendsto_of_scaleMean
#print axioms finitePrefixMean_tendsto_of_cesaroMeanReal
#print axioms prefixVectorDistribution_tendsto_of_characteristics
#print axioms naturalFrequency_of_indicator_scales

end LambertDigits.Resonance.Natural
