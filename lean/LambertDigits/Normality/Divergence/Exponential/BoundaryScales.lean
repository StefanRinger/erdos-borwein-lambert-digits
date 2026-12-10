import LambertDigits.Normality.Divergence.ExponentialGeometry
import LambertDigits.Normality.Divergence.Exponential.APRemainderBudget
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderBoundaryScales

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.BoundaryScales
open APMoments
variable {a : ℕ} (d : MStarDataDiv a)

def boundary (Y : ℕ) : ℝ :=
  4 * (d.modulusNat Y : ℝ) * (Nat.sqrt (3*d.activeSampleSizeNat Y) : ℝ) * (Nat.log 2 (3*d.activeSampleSizeNat Y) : ℝ) / d.activeSampleSizeNat Y

/-- Paper: lem:Frest (Lemma F.3), actual active-scale AP boundary estimate. -/
theorem boundary_tendsto_zero : Tendsto (boundary d) atTop (𝓝 0) := by
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp d.activeSampleSizeNat_tendsto)).const_mul (16 / log 2)
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall fun Y => by unfold boundary; positivity) _ hlim
  filter_upwards [d.eventually_modulusNat_le_sampleSize_rpow (1/4) (by norm_num),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp d.activeSampleSizeNat_tendsto).eventually_ge_atTop 3] with Y hQ hN
  simp only [Function.comp_apply] at hN
  have hNnat : 3 ≤ d.activeSampleSizeNat Y := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < d.activeSampleSizeNat Y := by linarith
  have hs := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.boundary_sqrt_le (d.activeSampleSizeNat Y)
  have hl := LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.boundary_log_le hNnat
  have hpow : (d.activeSampleSizeNat Y : ℝ) ^ (1/4 : ℝ) * (d.activeSampleSizeNat Y : ℝ) ^ (1/2 : ℝ) / d.activeSampleSizeNat Y =
      1 / (d.activeSampleSizeNat Y : ℝ) ^ (1/4 : ℝ) := by
    calc
      _ = (d.activeSampleSizeNat Y : ℝ) ^ ((1/4 : ℝ)+(1/2 : ℝ)) / (d.activeSampleSizeNat Y : ℝ) ^ (1 : ℝ) := by
        rw [rpow_add hNpos, rpow_one]
      _ = (d.activeSampleSizeNat Y : ℝ) ^ ((1/4 : ℝ)+(1/2 : ℝ)-1) := (rpow_sub hNpos _ _).symm
      _ = (d.activeSampleSizeNat Y : ℝ) ^ (-(1/4 : ℝ)) := by congr 1; norm_num
      _ = _ := by simp only [rpow_neg hNpos.le, one_div]
  unfold boundary
  calc
    _ ≤ 4 * (d.activeSampleSizeNat Y : ℝ)^(1/4 : ℝ) * (2*(d.activeSampleSizeNat Y : ℝ)^(1/2 : ℝ)) *
        ((2/log 2)*log (d.activeSampleSizeNat Y : ℝ)) / d.activeSampleSizeNat Y := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      gcongr
    _ = (16/log 2) * (log (d.activeSampleSizeNat Y : ℝ)/(d.activeSampleSizeNat Y : ℝ)^(1/4 : ℝ)) := by
      calc
        _ = (16/log 2)*log (d.activeSampleSizeNat Y : ℝ) *
          ((d.activeSampleSizeNat Y : ℝ)^(1/4 : ℝ)*(d.activeSampleSizeNat Y : ℝ)^(1/2 : ℝ)/d.activeSampleSizeNat Y) := by ring
        _ = _ := by rw [hpow]; ring

/-- Paper: lem:Frest (Lemma F.3), actual active-scale AP boundary estimate. -/
theorem outside_boundary_tendsto_zero :
    Tendsto (fun Y => 4*(d.modulusNat Y : ℝ)*(Nat.sqrt (3*d.activeSampleSizeNat Y) : ℝ)/d.activeSampleSizeNat Y) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (boundary_tendsto_zero d)
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp d.activeSampleSizeNat_tendsto).eventually_ge_atTop 1] with Y hN
  simp only [Function.comp_apply] at hN
  have hNnat : 1 ≤ d.activeSampleSizeNat Y := by exact_mod_cast hN
  have hl : 1 ≤ Nat.log 2 (3*d.activeSampleSizeNat Y) :=
    (Nat.le_log_iff_pow_le (by norm_num : 1 < (2 : ℕ)) (by omega)).mpr (by omega)
  have hlr : (1 : ℝ) ≤ Nat.log 2 (3*d.activeSampleSizeNat Y) := by exact_mod_cast hl
  unfold boundary
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlr
    (show 0 ≤ 4*(d.modulusNat Y : ℝ)*(Nat.sqrt (3*d.activeSampleSizeNat Y) : ℝ) by positivity)

/-- Paper: lem:Frest (Lemma F.3), actual active-scale AP boundary estimate. -/
theorem small_boundary_tendsto_zero :
    Tendsto (fun Y => 4*(d.modulusNat Y : ℝ)*(Nat.log 2 (3*d.activeSampleSizeNat Y) : ℝ)/d.activeSampleSizeNat Y) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (boundary_tendsto_zero d)
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp d.activeSampleSizeNat_tendsto).eventually_ge_atTop 1] with Y hN
  simp only [Function.comp_apply] at hN
  have hNnat : 1 ≤ d.activeSampleSizeNat Y := by exact_mod_cast hN
  have hs : 1 ≤ Nat.sqrt (3*d.activeSampleSizeNat Y) := Nat.le_sqrt.mpr (by omega)
  have hsr : (1 : ℝ) ≤ Nat.sqrt (3*d.activeSampleSizeNat Y) := by exact_mod_cast hs
  unfold boundary
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (show 0 ≤ 4*(d.modulusNat Y : ℝ)*(Nat.log 2 (3*d.activeSampleSizeNat Y) : ℝ) by positivity)
    (sub_nonneg.mpr hsr)]

/-- Paper: lem:Frest (Lemma F.3), actual active-scale AP boundary estimate. -/
theorem repeatedMoment_tendsto_zero :
    Tendsto (fun Y => repeatedMomentBound (d.activeSampleSizeNat Y) (d.modulusNat Y) (d.dilationNat Y) (3*d.activeSampleSizeNat Y)) atTop (𝓝 0) := by
  have hd := (tendsto_natCast_atTop_atTop.comp (d.activeDilation_tendsto.comp tendsto_natCast_atTop_atTop) :
    Tendsto (fun Y => (d.dilationNat Y : ℝ)) atTop atTop).inv_tendsto_atTop
  simpa only [repeatedMomentBound, boundary, one_div, Pi.inv_apply, Function.comp_def, zero_add]
    using hd.add (boundary_tendsto_zero d)

/-- Paper: lem:Frest (Lemma F.3), actual active-scale AP boundary estimate. -/
theorem smallMoment_tendsto_one :
    Tendsto (fun Y => smallResidualMomentBound (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y)) atTop (𝓝 1) := by
  simpa only [smallResidualMomentBound, add_zero] using (small_boundary_tendsto_zero d).const_add 1

/-- Paper: lem:Frest (Lemma F.3), actual active-scale AP boundary estimate. -/
theorem small_prime_entropy_tendsto_zero :
    Tendsto (fun Y => (((smallPrimeWindow (d.dilationNat Y)).card : ℝ)/(d.dilationNat Y : ℝ)) *
      natMeanEntropyBound (smallResidualMomentBound (d.activeSampleSizeNat Y) (d.modulusNat Y) (3*d.activeSampleSizeNat Y))) atTop (𝓝 0) := by
  have hp := smallPrimeWindow_card_div_tendsto_zero_comp (d.activeDilation_tendsto.comp tendsto_natCast_atTop_atTop)
  have hs := continuous_natMeanEntropyBound.continuousAt.tendsto.comp (smallMoment_tendsto_one d)
  simpa only [Function.comp_def, zero_mul] using hp.mul hs

#print axioms boundary_tendsto_zero
#print axioms repeatedMoment_tendsto_zero
#print axioms small_prime_entropy_tendsto_zero
end LambertDigits.Normality.Divergence.Exponential.BoundaryScales
