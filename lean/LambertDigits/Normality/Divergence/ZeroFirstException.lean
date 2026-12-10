import LambertDigits.Normality.Divergence.ZeroSieveRemainder
import LambertDigits.Normality.Divergence.ZeroTailLimit
import LambertDigits.Resonance.ZeroBlocks.MStarFirstException

/-! # The common first exception at the actual active resonant scales -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: app:zero-blocks (Appendix F.4), the exact active site count
is negligible compared with the dyadic scale.
-/
theorem zeroSiteCount_div_index_tendsto_zero (P : Set ℕ)
    {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => (zeroSiteCount P B η N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  have hlog : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlim := LambertDigits.Resonance.ZeroBlocks.bounded_window_power_mul_negative_rpow_tendsto_zero
    (fun N => zeroSiteCount P B η N + 1)
    (2 * (4 / (η * Real.log (B : ℝ)) + 1)) (by positivity) 1
    (show (0 : ℝ) < 1 by norm_num)
    (eventually_zeroSiteCount_succ_loglog_bound P hB hη)
  simp only [Nat.cast_add, Nat.cast_one, pow_one, neg_div, neg_mul,
    Real.rpow_neg_one] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ hlim
  exact Eventually.of_forall (fun N => by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg N)))

/-- Paper: app:zero-blocks (Appendix F.4), every tested offset
eventually lies in the permitted dyadic range.
-/
theorem eventually_zeroSiteCount_le_index (P : Set ℕ)
    {B : ℕ} (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, zeroSiteCount P B η N ≤ N := by
  filter_upwards [(zeroSiteCount_div_index_tendsto_zero P hB hη).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℕ)] with N hsmall hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : (zeroSiteCount P B η N : ℝ) < (N : ℝ) := by
    simpa only [one_mul] using (div_lt_iff₀ hNpos).mp hsmall
  exact_mod_cast hlt.le

/-- Paper: app:zero-blocks (Appendix F.4), the true regularity
error ratio tends to zero even for arbitrarily slow active divergence.
-/
theorem zeroSiteCount_div_cutoff_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => (zeroSiteCount P B η N : ℝ) /
      (zeroSmallCutoff P N : ℝ)) atTop (𝓝 0) := by
  have hlim := zeroSitePower_div_cutoff_tendsto_zero hdiv hB hη 1
  simp only [pow_one] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ hlim
  exact Eventually.of_forall (fun N =>
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- Paper: app:zero-blocks (Appendix F.4), the actual regularity
exception has vanishing dyadic frequency on every scale.
-/
theorem zeroIrregularFrequency_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (fun n => ¬ LambertDigits.Resonance.ZeroBlocks.IsRegular (zeroSmallCutoff P N)
        (zeroSiteCount P B η N) n) N) atTop (𝓝 0) :=
  LambertDigits.Resonance.ZeroBlocks.irregular_dyadicFrequency_tendsto_zero
    (Eventually.of_forall (zeroSmallCutoff_pos P))
    (eventually_zeroSiteCount_le_index P hB hη)
    (zeroSiteCount_div_cutoff_tendsto_zero hdiv hB hη)

/-- Paper: thm:zero (Theorem 6.2), the literal first exceptional
event combines regularity and the actual infinite coefficient tail at the same n. -/
theorem zeroFirstException_tendsto_zero {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (LambertDigits.Resonance.ZeroBlocks.firstException (zeroSmallCutoff d.P₀ N)
        (zeroSiteCount d.P₀ B d.tailExponent N) B g δ) N)
      atTop (𝓝 0) :=
  LambertDigits.Resonance.ZeroBlocks.dyadicFrequency_or_tendsto_zero
    (zeroIrregularFrequency_tendsto_zero d.active_divergence hB d.tailExponent_pos)
    (zeroTail_bad_tendsto_zero d hB hg hδ)

#check zeroSiteCount_div_index_tendsto_zero
#check eventually_zeroSiteCount_le_index
#check zeroSiteCount_div_cutoff_tendsto_zero
#check zeroIrregularFrequency_tendsto_zero
#check zeroFirstException_tendsto_zero
#print axioms zeroSiteCount_div_index_tendsto_zero
#print axioms eventually_zeroSiteCount_le_index
#print axioms zeroSiteCount_div_cutoff_tendsto_zero
#print axioms zeroIrregularFrequency_tendsto_zero
#print axioms zeroFirstException_tendsto_zero

end LambertDigits.Normality.Divergence
