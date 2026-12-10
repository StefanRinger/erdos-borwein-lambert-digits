import LambertDigits.Foundations.Analytic.RealScaleGrowth
import LambertDigits.Normality.Divergence.Pisot.Parameters
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderDensity

/-! Genuine finite read-mask density at the original frame modulus,
through all real scales. The pure power comparison is adapted from
LambertDigits.Normality.Divergence.Exponential.ReadDensity; its Nat scale is not used.
The proved Lemma is consumed without any literature parameter.
-/
noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the exact finite read-mask density
at the literal frame modulus is the already proved arithmetic octave density. -/
theorem realFrameReadDensityEqDivisorDensity (D : ℕ) :
    octaveDivisorDensity D (LambertDigits.Foundations.Entropy.frameworkModulus D) = LambertDigits.Arithmetic.Model.divisorDensity D := by
  rw [LambertDigits.Normality.Divergence.Pisot.framework_modulus_eq_dilation_crt_modulus]
  exact LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.octaveDensity_eq_divisorDensity D

/-- Paper: lem:Frest (Lemma F.3), the actual finite read density
is nonnegative at every dilation, including the initial scales. -/
theorem realFrameReadDensityNonneg (D : ℕ) :
    0 ≤ octaveDivisorDensity D (LambertDigits.Foundations.Entropy.frameworkModulus D) := by
  unfold octaveDivisorDensity
  positivity

/-- Paper: lem:erdos, lem:Frest (Lemmas F.3/the corresponding statement), the literal
logarithmic dilation lower bound turns the known divisor exponent into
the required nu exponent without any natural-scale substitution.
-/
theorem realDivisorPowerComparison {D : ℕ} {ν : ℝ} (hν : 0 < ν)
    (hlog : sqrt ν / 2 ≤ log (D : ℝ)) :
    (log (D : ℝ)) ^ (-1 / 16 : ℝ) ≤ 2 * ν ^ (-1 / 32 : ℝ) := by
  have hs : 0 < sqrt ν := sqrt_pos.mpr hν
  have hp := rpow_le_rpow_of_nonpos (by positivity : 0 < sqrt ν / 2)
    hlog (by norm_num : (-1 / 16 : ℝ) ≤ 0)
  have heq : (sqrt ν / 2) ^ (-1 / 16 : ℝ) =
      ν ^ (-1 / 32 : ℝ) * (2 : ℝ) ^ (1 / 16 : ℝ) := by
    rw [div_rpow hs.le (by norm_num), sqrt_eq_rpow, ← rpow_mul hν.le]
    norm_num only [show (1 / 2 : ℝ) * (-1 / 16) = -1 / 32 by norm_num]
    rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
  have htwo : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
    simpa using h
  rw [heq] at hp
  calc
    _ ≤ ν ^ (-1 / 32 : ℝ) * (2 : ℝ) ^ (1 / 16 : ℝ) := hp
    _ ≤ ν ^ (-1 / 32 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left htwo (rpow_nonneg hν.le _)
    _ = _ := by ring

/-- Paper: lem:erdos, lem:Frest (Lemmas F.3/the corresponding statement), the actual finite
frame density has the stated power majorant under the genuine elementary
scale bounds. These inputs are discharged below for both original scales.
-/
theorem realFrameReadDensityPowerBound {α : Type*} {l : Filter α}
    (D : α → ℕ) (ν : α → ℝ) (hD : Tendsto D l atTop) (hν : Tendsto ν l atTop)
    (hlog : ∀ᶠ x in l, sqrt (ν x) / 2 ≤ log (D x : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in l,
      octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) ≤ C * ν x ^ (-1 / 32 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hD.eventually_ge_atTop 3, hν.eventually_gt_atTop 0, hlog]
    with x hDx hνx hlogx
  rw [realFrameReadDensityEqDivisorDensity]
  calc
    _ ≤ C * (log (D x : ℝ)) ^ (-1 / 16 : ℝ) := hbound (D x) hDx
    _ ≤ C * (2 * ν x ^ (-1 / 32 : ℝ)) :=
      mul_le_mul_of_nonneg_left (realDivisorPowerComparison hνx hlogx) hC.le
    _ = _ := by ring

/-- Paper: lem:Frest (Lemma F.3), the literal read density tends to
zero through an arbitrary genuine diverging frame scale. -/
theorem realFrameReadDensityTendsto {α : Type*} {l : Filter α}
    (D : α → ℕ) (ν : α → ℝ) (hD : Tendsto D l atTop) (hν : Tendsto ν l atTop)
    (hlog : ∀ᶠ x in l, sqrt (ν x) / 2 ≤ log (D x : ℝ)) :
    Tendsto (fun x => octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x))) l (𝓝 0) := by
  obtain ⟨C, _hC, hb⟩ := realFrameReadDensityPowerBound D ν hD hν hlog
  have hlim := ((tendsto_rpow_neg_atTop
    (by norm_num : (0 : ℝ) < 1 / 32)).comp hν).const_mul C
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall fun x => realFrameReadDensityNonneg (D x)) _ hlim
  simpa only [neg_div] using hb

/-- Paper: lem:Frest (Lemma F.3), the original finite read density
times log nu vanishes, using the proved the corresponding statement rather than a new density assumption.
-/
theorem realFrameReadDensityLogNuTendsto {α : Type*} {l : Filter α}
    (D : α → ℕ) (ν : α → ℝ) (hD : Tendsto D l atTop) (hν : Tendsto ν l atTop)
    (hlog : ∀ᶠ x in l, sqrt (ν x) / 2 ≤ log (D x : ℝ)) :
    Tendsto (fun x => octaveDivisorDensity (D x) (LambertDigits.Foundations.Entropy.frameworkModulus (D x)) * log (ν x))
      l (𝓝 0) := by
  obtain ⟨C, _hC, hb⟩ := realFrameReadDensityPowerBound D ν hD hν hlog
  have hlim := ((isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 32)).tendsto_div_nhds_zero.comp hν).const_mul C
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hν.eventually_ge_atTop 1] with x hx
    exact mul_nonneg (realFrameReadDensityNonneg (D x)) (log_nonneg hx)
  · filter_upwards [hb, hν.eventually_ge_atTop 1] with x hx hνx
    have hh := mul_le_mul_of_nonneg_right hx (log_nonneg hνx)
    apply hh.trans_eq
    rw [show (-1 / 32 : ℝ) = -(1 / 32 : ℝ) by ring, rpow_neg (by linarith : 0 ≤ ν x)]
    ring

/-- Paper: lem:Frest (Lemma F.3), the exact active read density
vanishes through every real source scale. -/
theorem realActiveReadDensityTendsto {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (fun Y : ℝ => octaveDivisorDensity (d.activeDilation Y)
      (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y))) atTop (𝓝 0) :=
  realFrameReadDensityTendsto d.activeDilation d.activeNu
    d.activeDilation_tendsto d.activeNu_tendsto (realActiveLogDilationLower d)

/-- Paper: lem:Frest (Lemma F.3), the exact active read density
times log nu vanishes at all real scales, without an active-density hypothesis. -/
theorem realActiveReadDensityLogNuTendsto {a : ℕ} (d : MStarDataDiv a) :
    Tendsto (fun Y : ℝ => octaveDivisorDensity (d.activeDilation Y)
      (LambertDigits.Foundations.Entropy.frameworkModulus (d.activeDilation Y)) * log (d.activeNu Y)) atTop (𝓝 0) :=
  realFrameReadDensityLogNuTendsto d.activeDilation d.activeNu
    d.activeDilation_tendsto d.activeNu_tendsto (realActiveLogDilationLower d)

/-- Paper: lem:Frest (Lemma F.3), the exact additive read density
vanishes at the literal loglogY scale, still with real Y and N. -/
theorem realAdditiveReadDensityTendsto :
    Tendsto (fun Y : ℝ => octaveDivisorDensity (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
      (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y))) atTop (𝓝 0) :=
  realFrameReadDensityTendsto LambertDigits.Arithmetic.Model.PaperParameter.D LambertDigits.Arithmetic.Model.PaperParameter.nu
    LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto realAdditiveLogDilationLower

/-- Paper: lem:Frest (Lemma F.3), the original additive read density
times log nu vanishes through every real source scale. -/
theorem realAdditiveReadDensityLogNuTendsto :
    Tendsto (fun Y : ℝ => octaveDivisorDensity (LambertDigits.Arithmetic.Model.PaperParameter.D Y)
      (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y)) * log (LambertDigits.Arithmetic.Model.PaperParameter.nu Y))
      atTop (𝓝 0) :=
  realFrameReadDensityLogNuTendsto LambertDigits.Arithmetic.Model.PaperParameter.D LambertDigits.Arithmetic.Model.PaperParameter.nu
    LambertDigits.Arithmetic.Model.PaperParameter.D_tendsto LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto realAdditiveLogDilationLower

end LambertDigits.Foundations.Analytic
