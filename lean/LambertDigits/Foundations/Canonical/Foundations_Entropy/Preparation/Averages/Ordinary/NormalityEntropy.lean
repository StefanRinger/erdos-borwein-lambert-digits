import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.NonNormal
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveToNormal

/-!
# Normality and entropy at every real dyadic scale

The reverse direction of the existing entropy criterion first follows from
normality at natural scales.  A uniform scale comparison then passes to every
real scale, with the ceiling approximation chosen after the tolerance.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- Ordinary normality gives uniform dyadic word frequencies at every real scale. -/
theorem tendsto_dyadicFreq_of_isNormal {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (h : PrimeGapNormality.BFree.IsNormal B α) (R v : ℕ) (hv : v < B ^ R) :
    Tendsto (fun N : ℝ => dyadicFreq B R α N v) atTop
      (𝓝 ((B : ℝ) ^ R)⁻¹) := by
  have hceil : Tendsto (fun N : ℝ => ⌈N⌉₊) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b : ℝ)] with N hN
    exact_mod_cast hN.trans (Nat.le_ceil N)
  have hnat := (tendsto_dyadicFreq_nat_of_isNormal hB h R v hv).comp hceil
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let θ : ℝ := min 1 (ε / 56)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθε : 14 * θ ≤ ε / 4 := by
    have ht : θ ≤ ε / 56 := min_le_right _ _
    linarith
  have hnear := (Metric.tendsto_nhds.mp hnat) (ε / 2) (by positivity)
  filter_upwards [hnear, eventually_ge_atTop (4 / θ)] with N hn hN
  have hN0 : 0 ≤ N := (div_nonneg (by norm_num) hθ.le).trans hN
  have hθN : 4 ≤ θ * N := by
    have hN' := (div_le_iff₀ hθ).mp hN
    nlinarith
  have hceil_le : (⌈N⌉₊ : ℝ) ≤ (1 + θ) * N := by
    have hc := Nat.ceil_lt_add_one hN0
    nlinarith
  have hclose := abs_dyadicFreq_sub_le_of_close_scale B R α hθ hθ1 hN
    (Nat.le_ceil N) hceil_le v
  rw [Real.dist_eq] at hn ⊢
  calc |dyadicFreq B R α N v - ((B : ℝ) ^ R)⁻¹|
      ≤ |dyadicFreq B R α N v - dyadicFreq B R α (⌈N⌉₊ : ℝ) v| +
        |dyadicFreq B R α (⌈N⌉₊ : ℝ) v - ((B : ℝ) ^ R)⁻¹| := abs_sub_le _ _ _
    _ < ε := by dsimp only [Function.comp_apply] at hn; linarith

/-- Ordinary normality forces maximal fixed-word entropy at every real dyadic scale. -/
theorem tendsto_dyadicEntropy_of_isNormal {B : ℕ} (hB : 2 ≤ B) {α : ℝ}
    (h : PrimeGapNormality.BFree.IsNormal B α) (R : ℕ) :
    Tendsto (fun N : ℝ => blockEntropy B R (dyadicFreq B R α N)) atTop
      (𝓝 (R * logb 2 B)) := by
  have hBR : (0 : ℝ) < (B : ℝ) ^ R := pow_pos (by exact_mod_cast (by omega : 0 < B)) R
  have hsum : Tendsto (fun N : ℝ =>
      ∑ v ∈ range (B ^ R), Real.negMulLog (dyadicFreq B R α N v)) atTop
      (𝓝 (∑ _v ∈ range (B ^ R), Real.negMulLog (((B : ℝ) ^ R)⁻¹))) := by
    refine tendsto_finsetSum _ fun v hv => ?_
    exact (Real.continuous_negMulLog.tendsto _).comp
      (tendsto_dyadicFreq_of_isNormal hB h R v (mem_range.1 hv))
  have hval : ∑ _v ∈ range (B ^ R), Real.negMulLog (((B : ℝ) ^ R)⁻¹) =
      R * Real.log B := by
    rw [sum_const, card_range, nsmul_eq_mul]
    unfold Real.negMulLog
    rw [Real.log_inv, Real.log_pow, neg_mul_neg]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hBR.ne', one_mul]
  rw [hval] at hsum
  simpa only [blockEntropy, logb, mul_div_assoc] using hsum.div_const (Real.log 2)

/-- The unchanged ordinary-normality predicate is equivalent to the full real-scale
entropy limit.  In particular the right-hand side has no chosen scale subsequence. -/
theorem isNormal_iff_dyadicEntropy {B : ℕ} (hB : 2 ≤ B) (α : ℝ) :
    PrimeGapNormality.BFree.IsNormal B α ↔
      ∀ R : ℕ, 1 ≤ R → Tendsto
        (fun N : ℝ => blockEntropy B R (dyadicFreq B R α N)) atTop
        (𝓝 (R * logb 2 B)) :=
  ⟨fun h R _ => tendsto_dyadicEntropy_of_isNormal hB h R,
    isNormal_of_tendsto_dyadicEntropy hB α⟩

end LambertDigits.Averages
