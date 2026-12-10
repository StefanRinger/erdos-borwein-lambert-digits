import LambertDigits.Normality.Divergence.ExponentialGeometry
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderDensity

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.ReadDensity
variable {a : ℕ} (d : MStarDataDiv a)

/-- Paper: lem:Frest (Lemma F.3), literal active dilation scale. -/
theorem logDLower (Y : ℕ) (hν : 16 ≤ d.activeNu (Y : ℝ)) :
    Real.sqrt (d.activeNu (Y : ℝ)) / 2 ≤ Real.log (d.dilationNat Y) := by
  have hn : 0 ≤ d.activeNu (Y : ℝ) := by linarith
  have hs := Real.sqrt_nonneg (d.activeNu (Y : ℝ))
  have hs4 : 4 ≤ Real.sqrt (d.activeNu (Y : ℝ)) := by nlinarith [Real.sq_sqrt hn]
  have hexp : 2 ≤ Real.exp (Real.sqrt (d.activeNu (Y : ℝ))) := by
    nlinarith [Real.add_one_le_exp (Real.sqrt (d.activeNu (Y : ℝ)))]
  have hfloor := Nat.lt_floor_add_one (Real.exp (Real.sqrt (d.activeNu (Y : ℝ))))
  change Real.exp (Real.sqrt (d.activeNu (Y : ℝ))) < (d.dilationNat Y : ℝ) + 1 at hfloor
  have hhalf : Real.exp (Real.sqrt (d.activeNu (Y : ℝ))) / 2 ≤ (d.dilationNat Y : ℝ) := by linarith
  have hl := Real.log_le_log (by positivity : 0 < Real.exp (Real.sqrt (d.activeNu (Y : ℝ))) / 2) hhalf
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_exp] at hl
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

def rhoMajorant (Y : ℕ) : ℝ := (Real.log (d.dilationNat Y)) ^ (-1 / 16 : ℝ)

/-- Paper: lem:Frest (Lemma F.3), literal active dilation scale. -/
theorem rhoMajorant_nonneg (Y : ℕ) : 0 ≤ (rhoMajorant d) Y := by
  apply Real.rpow_nonneg
  apply Real.log_nonneg
  exact_mod_cast d.dilationNat_pos Y

/-- Paper: lem:Frest (Lemma F.3), literal active dilation scale. -/
theorem rhoMajorant_le (Y : ℕ) (hν : 16 ≤ d.activeNu (Y : ℝ)) :
    (rhoMajorant d) Y ≤ 2 * (d.activeNu (Y : ℝ)) ^ (-1 / 32 : ℝ) := by
  have hn : 0 ≤ d.activeNu (Y : ℝ) := by linarith
  have hs : 0 < Real.sqrt (d.activeNu (Y : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Real.sqrt (d.activeNu (Y : ℝ)) / 2)
    ((logDLower d) Y hν) (by norm_num : (-1 / 16 : ℝ) ≤ 0)
  change (rhoMajorant d) Y ≤ _ at hp
  have heq : (Real.sqrt (d.activeNu (Y : ℝ)) / 2) ^ (-1 / 16 : ℝ) =
      (d.activeNu (Y : ℝ)) ^ (-1 / 32 : ℝ) * (2 : ℝ) ^ (1 / 16 : ℝ) := by
    rw [Real.div_rpow hs.le (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
    norm_num only [show (1 / 2 : ℝ) * (-1 / 16) = -1 / 32 by norm_num]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
  have htwo : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
    simpa using h
  rw [heq] at hp
  calc
    (rhoMajorant d) Y ≤ (d.activeNu (Y : ℝ)) ^ (-1 / 32 : ℝ) * (2 : ℝ) ^ (1 / 16 : ℝ) := hp
    _ ≤ (d.activeNu (Y : ℝ)) ^ (-1 / 32 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hn _)
    _ = _ := by ring

def readDensity (Y : ℕ) : ℝ := octaveDivisorDensity (d.dilationNat Y) (d.modulusNat Y)

/-- Paper: lem:Frest (Lemma F.3), exact arithmetic read density at the active scale. -/
theorem readDensity_nonneg (Y : ℕ) : 0 ≤ (readDensity d) Y := by
  unfold readDensity octaveDivisorDensity
  positivity

/-- Paper: lem:Frest (Lemma F.3), exact arithmetic read density at the active scale. -/
theorem readDensity_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in atTop, (readDensity d) Y ≤ C * (d.activeNu (Y : ℝ))^(-1/32 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [(d.activeDilation_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3, (d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16]
    with Y hD hn
  have hscale := rhoMajorant_le d Y hn
  change (log (d.dilationNat Y : ℝ))^(-1/16 : ℝ) ≤ 2*(d.activeNu (Y : ℝ))^(-1/32 : ℝ) at hscale
  rw [readDensity, MStarDataDiv.modulusNat, LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.octaveDensity_eq_divisorDensity]
  exact (hbound (d.dilationNat Y) hD).trans ((mul_le_mul_of_nonneg_left hscale hC.le).trans_eq (by ring))

/-- Paper: lem:Frest (Lemma F.3), exact arithmetic read density at the active scale. -/
theorem readDensity_tendsto_zero : Tendsto (readDensity d) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := (readDensity_power_bound d)
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/32)).comp (d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop)).const_mul C
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall (readDensity_nonneg d)) _ hlim
  simpa only [neg_div] using hb

/-- Paper: lem:Frest (Lemma F.3), exact arithmetic read density at the active scale. -/
theorem readDensity_mul_log_nu_tendsto_zero :
    Tendsto (fun Y => (readDensity d) Y * log (d.activeNu (Y : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := (readDensity_power_bound d)
  have hlim := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).tendsto_div_nhds_zero.comp
    (d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop)).const_mul C
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [(d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with Y hn
    exact mul_nonneg ((readDensity_nonneg d) Y) (log_nonneg hn)
  · filter_upwards [hb, (d.activeNu_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with Y h hn
    simp only [Function.comp_apply] at hn
    have hh := mul_le_mul_of_nonneg_right h (log_nonneg hn)
    apply hh.trans_eq
    rw [show (-1/32 : ℝ) = -(1/32 : ℝ) by ring, rpow_neg (by linarith : 0 ≤ d.activeNu (Y : ℝ))]
    ring

#print axioms readDensity_power_bound
#print axioms readDensity_mul_log_nu_tendsto_zero
end LambertDigits.Normality.Divergence.Exponential.ReadDensity
