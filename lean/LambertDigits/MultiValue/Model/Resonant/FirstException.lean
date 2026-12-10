import LambertDigits.MultiValue.Model.Resonant.Tail
import LambertDigits.Normality.Divergence.ZeroTailLimit
import LambertDigits.Normality.Divergence.ZeroFirstException

/-! # The actual multi-value resonant first exception has vanishing frequency -/

noncomputable section
open Finset Filter LambertDigits.Normality.Divergence
open scoped BigOperators Classical Topology
namespace LambertDigits.MultiValue.Model.Resonant

/-- The actual fractional
moment of the infinite tail tends to zero on all dyadic scales.
-/
theorem zeroTailMoment_tendsto_zero {rank B : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      (∑ n ∈ Ioc N (2 * N),
        (LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n
          (zeroSiteCount d.P₀ B d.tailExponent N)) ^ d.tailExponent))
      atTop (𝓝 0) := by
  obtain ⟨C, T, hC, _hT, hbound⟩ := zeroTailMomentBound d hB hg
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono' atTop
      (Eventually.of_forall (fun N => show N ≤ 2 * N by omega)) tendsto_id
  have hfar := (fractionalForwardError_tendsto_zero hB1 d.tailExponent_pos T).comp h2N
  have hlim := (LambertDigits.Normality.Divergence.zeroTailNearFactor_tendsto_zero d.majorantModel hB hC.le).add hfar
  simp only [add_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun N => mul_nonneg (by positivity)
      (sum_nonneg (fun n _ => Real.rpow_nonneg
        (LambertDigits.Resonance.ZeroBlocks.absoluteFarTail_nonneg B g n _) _)))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact hbound N _ hN

/-- The actual first tail exception
has density zero for the new divergence class at every fixed threshold.
-/
theorem zeroTail_bad_tendsto_zero {rank B : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (fun n => δ ≤ LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n
        (zeroSiteCount d.P₀ B d.tailExponent N)) N) atTop (𝓝 0) := by
  have hlim := (zeroTailMoment_tendsto_zero d hB hg).div_const (δ ^ d.tailExponent)
  simp only [zero_div] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun N => by
      unfold LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      positivity)
  · exact Eventually.of_forall (fun N => zeroTailFrequency_le_moment d g N _ hδ)

/-- true regularity and the actual infinite tail
have a common vanishing exceptional frequency.
-/
theorem zeroFirstException_tendsto_zero {rank B : ℕ} {a : Fin rank → ℕ}
    (d : MultiValueData a) (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (LambertDigits.Resonance.ZeroBlocks.firstException (zeroSmallCutoff d.P₀ N)
        (zeroSiteCount d.P₀ B d.tailExponent N) B g δ) N)
      atTop (𝓝 0) :=
  LambertDigits.Resonance.ZeroBlocks.dyadicFrequency_or_tendsto_zero
    (LambertDigits.Normality.Divergence.zeroIrregularFrequency_tendsto_zero d.active_divergence hB d.tailExponent_pos)
    (zeroTail_bad_tendsto_zero d hB hg hδ)

#print axioms zeroTailMoment_tendsto_zero
#print axioms zeroTail_bad_tendsto_zero
#print axioms zeroFirstException_tendsto_zero
end LambertDigits.MultiValue.Model.Resonant
