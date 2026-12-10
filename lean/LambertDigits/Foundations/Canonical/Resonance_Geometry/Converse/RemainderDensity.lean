import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderWindowScales
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

/-! # Exact arithmetic read density and the already proved Lemma

The density in the genuine sparse remainder is identified exactly with
the density. The enlarged CRT modulus is a positive multiple of the
same lcm period. Thus no Ford input or other external analytic assumption
is needed in the present remainder entropy argument.
-/

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments
open scoped Classical Topology
noncomputable section

/-- Enlarging the period by the small prime product preserves every
residue, including zero, and preserves the exact divisor-union density. -/
theorem octaveDensity_eq_divisorDensity (D : ℕ) :
    octaveDivisorDensity D (dilationCRTModulus D) = LambertDigits.Arithmetic.Model.divisorDensity D := by
  have hL : Nat.lcmUpto D ∣ dilationCRTModulus D := by
    change dilationLcm D ∣ dilationLcm D * _
    exact dvd_mul_right _ _
  have hpred : hasOctaveDivisor D = LambertDigits.Averages.octaveHit D := by
    funext n
    exact propext (LambertDigits.Arithmetic.Model.divisor_density_event_iff D n)
  rw [LambertDigits.Arithmetic.Model.divisor_density_eq_octave_density, octaveDivisorDensity, ← sum_boole, hpred]
  exact LambertDigits.Averages.octaveDensity_eq_mean_of_period_dvd (dilationCRTModulus_pos D) hL

def readDensity (Y : ℕ) : ℝ := octaveDivisorDensity (D Y) (Q Y)

theorem readDensity_nonneg (Y : ℕ) : 0 ≤ readDensity Y := by
  unfold readDensity octaveDivisorDensity
  positivity

/-- The exact finite mask density has the paper's nu^(-1/32) rate. -/
theorem readDensity_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop, readDensity Y ≤ C * (nu Y)^(-1/32 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [D_tendsto.eventually_ge_atTop 3, nu_tendsto.eventually_ge_atTop 16]
    with Y hD hn
  have hscale := LambertDigits.Arithmetic.Model.PaperParameter.rho_majorant_le (Y : ℝ) hn
  change (log (D Y : ℝ))^(-1/16 : ℝ) ≤ 2*(nu Y)^(-1/32 : ℝ) at hscale
  rw [readDensity, Q, octaveDensity_eq_divisorDensity]
  exact (hbound (D Y) hD).trans ((mul_le_mul_of_nonneg_left hscale hC.le).trans_eq (by ring))

theorem readDensity_tendsto_zero : Tendsto readDensity atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := readDensity_power_bound
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/32)).comp nu_tendsto).const_mul C
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall readDensity_nonneg) _ hlim
  simpa only [neg_div] using hb

theorem readDensity_mul_log_nu_tendsto_zero :
    Tendsto (fun Y => readDensity Y * log (nu Y)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := readDensity_power_bound
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).tendsto_div_nhds_zero.comp
    nu_tendsto).const_mul C
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [nu_tendsto.eventually_ge_atTop 1] with Y hn
    exact mul_nonneg (readDensity_nonneg Y) (log_nonneg hn)
  · filter_upwards [hb, nu_tendsto.eventually_ge_atTop 1] with Y h hn
    have hh := mul_le_mul_of_nonneg_right h (log_nonneg hn)
    apply hh.trans_eq
    rw [show (-1/32 : ℝ) = -(1/32 : ℝ) by ring, rpow_neg (by linarith : 0 ≤ nu Y)]
    ring

theorem readDensity_outside_entropy_tendsto_zero :
    Tendsto (fun Y => readDensity Y *
      (log (outsideMomentBound (D Y) (w Y) (z Y) (N Y) (Q Y) (3*N Y) + 1) + 1))
      atTop (𝓝 0) := by
  have hlim := (readDensity_tendsto_zero.mul_const (log 22 + 1)).add
    readDensity_mul_log_nu_tendsto_zero
  simp only [zero_mul, zero_add] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun Y => by
      have hp := outsideMomentBound_pos (D Y) (w Y) (z Y) (N Y) (Q Y) (3*N Y)
      exact mul_nonneg (readDensity_nonneg Y)
        (add_nonneg (log_nonneg (by linarith)) zero_le_one)
  · filter_upwards [outsideMoment_le_eventually, nu_tendsto.eventually_ge_atTop 1] with Y hb hn
    have hp := outsideMomentBound_pos (D Y) (w Y) (z Y) (N Y) (Q Y) (3*N Y)
    have hlog : log (outsideMomentBound (D Y) (w Y) (z Y) (N Y) (Q Y) (3*N Y) + 1) ≤
        log 22 + log (nu Y) := by
      have hh := log_le_log (by linarith : 0 < outsideMomentBound (D Y) (w Y) (z Y)
        (N Y) (Q Y) (3*N Y) + 1) (show outsideMomentBound (D Y) (w Y) (z Y)
        (N Y) (Q Y) (3*N Y) + 1 ≤ 22 * nu Y by linarith)
      rw [log_mul (by norm_num) (by linarith : nu Y ≠ 0)] at hh
      exact hh
    calc
      _ ≤ readDensity Y * ((log 22 + log (nu Y)) + 1) :=
        mul_le_mul_of_nonneg_left (show _ + 1 ≤ _ + 1 by linarith [hlog]) (readDensity_nonneg Y)
      _ = readDensity Y * (log 22 + 1) + readDensity Y * log (nu Y) := by ring

/-- The complete genuine large-prime V/Q contribution vanishes after
the exact read-density factor, including the prime-dependent G values. -/
theorem readDensity_largeRecord_entropy_tendsto_zero {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => readDensity Y *
      largeRecordEntropyBudget d (N Y) (Q Y) (D Y) (3*N Y) (w Y) (z Y)) atTop (𝓝 0) := by
  have hQ := natMeanEntropyBound_tendsto_zero repeatedMoment_tendsto_zero
  have hG := repeatedMoment_tendsto_zero.mul_const (log (8*d.majorantBase^2 : ℕ))
  have hsmall := readDensity_tendsto_zero.mul (hQ.add hG)
  have hh := readDensity_outside_entropy_tendsto_zero.add hsmall
  simpa only [largeRecordEntropyBudget, mul_add, add_zero, zero_mul, zero_add] using hh

#print axioms octaveDensity_eq_divisorDensity
#print axioms readDensity_power_bound
#print axioms readDensity_largeRecord_entropy_tendsto_zero

end
end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
