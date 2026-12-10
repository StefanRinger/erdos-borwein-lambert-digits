import LambertDigits.Additive.Phases
import LambertDigits.Additive.Model.TamePairDistances
import LambertDigits.Collision.FourierPairs
import LambertDigits.Collision.LowFrequencyDefinition

/-! # Exact Fourier decomposition of the additive collision count

Copied general tame Fourier-pair identities from LambertDigits.Additive.Model. The phase
import is the pure LambertDigits.Additive copy. The finite identities hold for every
f: ℕ → ℕ and use the unchanged collision count C_f.
-/

noncomputable section
open Finset MeasureTheory LambertDigits.Collision
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
def plusDefectF (f : ℕ → ℕ) (n b : ℕ) : ℤ :=
  (f (n + b) : ℤ) - (f n : ℤ) + (b : ℤ)

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
@[simp] theorem plus_defect_f_cast (f : ℕ → ℕ) (n b : ℕ) :
    (plusDefectF f n b : ℝ) = (f (n + b) : ℝ) - (f n : ℝ) + (b : ℝ) := by
  simp only [plusDefectF, Int.cast_add, Int.cast_sub, Int.cast_natCast]

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem plus_defect_f_eq_zero_iff (f : ℕ → ℕ) (n b : ℕ) :
    plusDefectF f n b = 0 ↔ shift f n = shift f (n + b) := by
  unfold plusDefectF shift
  omega

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
def plusPhasesMeanF (f : ℕ → ℕ) (θ : ℝ) (b : ℕ) (u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
    ePhase (θ * (plusDefectF f n b : ℝ))

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
def fullPlusContributionF (f : ℕ → ℕ) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
    ∫ θ, plusPhasesMeanF f θ b u ∂frequencyMass

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
def deepPlusContributionF (f : ℕ → ℕ) (X u : ℝ) : ℂ :=
  (1 / (u : ℂ)) * ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
    ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, kernel (L₀ X) (plusDefectF f n b : ℝ)

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem plus_phases_mean_f_continuous (f : ℕ → ℕ) (b : ℕ) (u : ℝ) :
    Continuous (fun θ => plusPhasesMeanF f θ b u) := by
  apply continuous_const.mul
  apply continuous_finset_sum
  intro n hn
  exact continuous_ePhase.comp (continuous_id.mul continuous_const)

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem plus_phases_mean_f_eq_correlation (f : ℕ → ℕ) (θ : ℝ) (b : ℕ) (u : ℝ) :
    plusPhasesMeanF f θ b u = ePhase (θ * (b : ℝ)) * fCorrelation f θ (b : ℤ) u := by
  unfold plusPhasesMeanF fCorrelation
  rw [normalized_correlation_w1, mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
  have hnb0 : 0 < n + b := by omega
  rw [add_zero, ← Nat.cast_add, integer_valued_extension_nat hn0,
    integer_valued_extension_nat hnb0]
  simp only [additivePhase, ← ePhase_add]
  congr 1
  simp only [plus_defect_f_cast]
  ring

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem full_plus_pair_sources_f_fourier (f : ℕ → ℕ) (b : ℕ) (u : ℝ) :
    (∫ θ, plusPhasesMeanF f θ b u ∂frequencyMass) =
      ((fullPairSources (shift f) ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℂ) / (u : ℂ) := by
  have hf := finite_count_fourier (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) (fun n => plusDefectF f n b)
  have hset : (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter (fun n => plusDefectF f n b = 0) =
      fullPairSources (shift f) ⌊u⌋₊ ⌊2 * u⌋₊ b := by
    ext n
    simp only [mem_filter, fullPairSources, plus_defect_f_eq_zero_iff]
  rw [hset] at hf
  unfold plusPhasesMeanF
  rw [integral_const_mul]
  have hint : (∫ θ, ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
      ePhase (θ * (plusDefectF f n b : ℝ)) ∂frequencyMass) =
      ((fullPairSources (shift f) ⌊u⌋₊ ⌊2 * u⌋₊ b).card : ℂ) := by
    rw [frequencyMass, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    exact hf.symm
  rw [hint]
  ring

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem full_plus_contribution_f_eq_short_sum (f : ℕ → ℕ) (X u : ℝ) :
    fullPlusContributionF f X u = (fullPlusShortSumF f X u : ℂ) := by
  unfold fullPlusContributionF fullPlusShortSumF
  simp only [full_plus_pair_sources_f_fourier, ← sum_div, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem high_plus_contribution_f_eq_phases_mean (f : ℕ → ℕ) (X u : ℝ) :
    highPlusContributionF f X u = ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ∫ θ, (highWeight X θ : ℂ) * plusPhasesMeanF f θ b u ∂frequencyMass := by
  unfold highPlusContributionF highPlusGeneral
  apply sum_congr rfl
  intro b hb
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [plus_phases_mean_f_eq_correlation]
  unfold highPlusFactor fCorrelation
  ring

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem deep_plus_contribution_f_eq_phases_mean (f : ℕ → ℕ) {X : ℝ}
    (hL : 4 ≤ L₀ X) (u : ℝ) :
    deepPlusContributionF f X u = ∑ b ∈ Icc 1 (LambertDigits.Collision.H X),
      ∫ θ, (eta (L₀ X * θ) : ℂ) * plusPhasesMeanF f θ b u ∂frequencyMass := by
  unfold deepPlusContributionF
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  unfold plusPhasesMeanF
  have hpoint (θ : ℝ) : (eta (L₀ X * θ) : ℂ) *
      ((1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        ePhase (θ * (plusDefectF f n b : ℝ))) =
      (1 / (u : ℂ)) * ∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊,
        (eta (L₀ X * θ) : ℂ) * ePhase (θ * (plusDefectF f n b : ℝ)) := by
    rw [← mul_sum]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro n hn
    simpa only [frequencyMass, neg_div] using
      kernel_eq_setIntegral hL (plusDefectF f n b : ℝ)
  · intro n hn
    exact ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (continuous_ePhase.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Fourier identity. -/
theorem full_plus_contribution_f_eq_deep_add_high (f : ℕ → ℕ) {X : ℝ}
    (hL : 4 ≤ L₀ X) (u : ℝ) :
    fullPlusContributionF f X u = deepPlusContributionF f X u + highPlusContributionF f X u := by
  rw [deep_plus_contribution_f_eq_phases_mean f hL, high_plus_contribution_f_eq_phases_mean,
    ← sum_add_distrib]
  unfold fullPlusContributionF
  apply sum_congr rfl
  intro b hb
  have hl : Integrable (fun θ => (eta (L₀ X * θ) : ℂ) * plusPhasesMeanF f θ b u)
      frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (plus_phases_mean_f_continuous f b u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun θ => (highWeight X θ : ℂ) * plusPhasesMeanF f θ b u)
      frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (plus_phases_mean_f_continuous f b u)).continuousOn.integrableOn_Icc
  rw [← integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [highWeight, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), collision decomposition.
The actual unordered pair count is controlled by distant pairs, the source
boundary, and the two actual frequency contributions. -/
theorem absolute_plus_f_le_frequency_error (f : ℕ → ℕ) {X u : ℝ}
    (hL : 4 ≤ L₀ X) (hu : 0 < u) :
    |C_f f u - 1 / 2| ≤ farF f X u + (LambertDigits.Collision.H X : ℝ) ^ 2 / u +
      ‖deepPlusContributionF f X u - (1 / 2 : ℂ)‖ + ‖highPlusContributionF f X u‖ := by
  have hfull := full_plus_contribution_f_eq_deep_add_high f hL u
  have hnorm : ‖(C_f f u : ℂ) - fullPlusContributionF f X u‖ =
      |C_f f u - fullPlusShortSumF f X u| := by
    rw [full_plus_contribution_f_eq_short_sum, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hdecomp : (C_f f u : ℂ) - (1 / 2 : ℂ) =
      ((C_f f u : ℂ) - fullPlusContributionF f X u) +
        (deepPlusContributionF f X u - (1 / 2 : ℂ)) + highPlusContributionF f X u := by
    rw [hfull]
    ring
  have htri := norm_add_le ((C_f f u : ℂ) - fullPlusContributionF f X u)
    (deepPlusContributionF f X u - (1 / 2 : ℂ))
  have htri' := norm_add_le
    (((C_f f u : ℂ) - fullPlusContributionF f X u) +
      (deepPlusContributionF f X u - (1 / 2 : ℂ))) (highPlusContributionF f X u)
  rw [← hdecomp] at htri'
  have ht : ‖(C_f f u : ℂ) - (1 / 2 : ℂ)‖ = |C_f f u - 1 / 2| := by
    have hc : ((C_f f u - 1 / 2 : ℝ) : ℂ) = (C_f f u : ℂ) - (1 / 2 : ℂ) := by
      push_cast
      rfl
    rw [← hc, Complex.norm_real, Real.norm_eq_abs]
  rw [ht] at htri'
  rw [hnorm] at htri
  have herr := c_f_sub_full_plus_short_sum f (X := X) hu
  linarith

#print axioms plus_defect_f_eq_zero_iff
#print axioms plus_phases_mean_f_eq_correlation
#print axioms full_plus_pair_sources_f_fourier
#print axioms full_plus_contribution_f_eq_deep_add_high
#print axioms absolute_plus_f_le_frequency_error

end LambertDigits.Additive.Model
