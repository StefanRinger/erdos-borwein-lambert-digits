

import LambertDigits.Partial.ActiveFarPairs
import LambertDigits.NumberFields.Galois.LowFrequencyActiveArith
import LambertDigits.Foundations.Canonical.Binary.ProxyHighIntegrability

/-!
# Exact Fourier decomposition of the partially active periodic class kernel

The high-frequency part is literally the existing `highSum` with the
actual periodic class tests. Boundedness by one suffices for its
integrability; the correlation estimate is inserted later after splitting
into fixed source progressions with pure multiplicative activity tests.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision MeasureTheory
open LambertDigits.Binary.ProxyHighFrequency
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def activePhasesTest (f : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℂ :=
  (f n : ℂ) * ePhase (θ * d.activeOmega n)

theorem active_phases_test_continuous (f : ℕ → ℝ) (n : ℕ) :
    Continuous (fun θ => d.activePhasesTest f θ n) :=
  continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

theorem active_phases_test_norm_le (f : ℕ → ℝ) (hf : ∀ n, f n = 0 ∨ f n = 1)
    (θ : ℝ) (n : ℕ) : ‖d.activePhasesTest f θ n‖ ≤ 1 := by
  rcases hf n with hn | hn <;> simp [activePhasesTest, hn]

def activeProxyPhasesMean (f : ℕ → ℝ) (gap target : ℕ) (u θ : ℝ) : ℂ :=
  sourcesMean u (fun n => (f n : ℂ) * (f (n + gap) : ℂ) *
    ePhase (θ * ((d.activeOmega (n + gap) : ℝ) - (d.activeOmega n : ℝ) - target)))

theorem active_proxy_phases_mean_continuous (f : ℕ → ℝ) (gap target : ℕ) (u : ℝ) :
    Continuous (d.activeProxyPhasesMean f gap target u) := by
  apply Continuous.div_const
  apply continuous_finset_sum
  intro n hn
  exact continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))

def activeProxyHighSum (f : ℕ → ℝ) (X u : ℝ) : ℂ :=
  highSum (fun θ => d.activePhasesTest f (-θ)) (d.activePhasesTest f)
    1 0 X u (Icc 1 (H X / t)) (fun q => t * q)

theorem active_proxy_high_sum_integrable (f : ℕ → ℝ)
    (hf : ∀ n, f n = 0 ∨ f n = 1) {X : ℝ} (hX : 1 ≤ X) :
    Integrable (fun u => ‖d.activeProxyHighSum f X u‖ / u) (scalesMass X) :=
  highSum_norm_div_integrable _ _
    (fun n => ((d.active_phases_test_continuous f n).comp continuous_neg).measurable)
    (fun n => (d.active_phases_test_continuous f n).measurable)
    (fun θ n => d.active_phases_test_norm_le f hf (-θ) n)
    (fun θ n => d.active_phases_test_norm_le f hf θ n)
    1 0 (Icc 1 (H X / t)) (fun q => t * q) hX

theorem active_proxy_phases_mean_correlation (f : ℕ → ℝ)
    (gap target : ℕ) (u θ : ℝ) :
    d.activeProxyPhasesMean f gap target u θ = ePhase (-θ * target) *
      normalizedCorrelation (d.activePhasesTest f (-θ)) (d.activePhasesTest f θ)
        1 0 0 (gap : ℤ) u := by
  have hsum : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, (f n : ℂ) * (f (n + gap) : ℂ) *
      ePhase (θ * ((d.activeOmega (n + gap) : ℝ) - (d.activeOmega n : ℝ) - target))) =
      ePhase (-θ * target) * ∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
        integerValuedExtension (d.activePhasesTest f (-θ)) ((n : ℤ) + 0) *
          integerValuedExtension (d.activePhasesTest f θ) ((n : ℤ) + gap) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0 : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
    have hng0 : 0 < n + gap := by omega
    rw [add_zero, ← Nat.cast_add, integer_valued_extension_nat hn0,
      integer_valued_extension_nat hng0]
    have hp : ePhase (θ * ((d.activeOmega (n + gap) : ℝ) -
        (d.activeOmega n : ℝ) - target)) =
        ePhase (-θ * target) * ePhase (-θ * d.activeOmega n) *
          ePhase (θ * d.activeOmega (n + gap)) := by
      rw [← ePhase_add, ← ePhase_add]
      congr 1
      ring
    rw [hp]
    unfold activePhasesTest
    ring
  unfold activeProxyPhasesMean sourcesMean
  rw [normalized_correlation_w1, hsum]
  simp only [LambertDigits.Arithmetic.Model.sample, add_zero, add_comm, mul_comm, mul_left_comm,
    mul_assoc, div_eq_mul_inv, one_mul]

theorem active_proxy_high_sum_phases (f : ℕ → ℝ) (X u : ℝ) :
    d.activeProxyHighSum f X u = ∑ q ∈ Icc 1 (H X / t),
      ∫ θ, (highWeight X θ : ℂ) *
        d.activeProxyPhasesMean f (t * q) q u θ ∂frequencyMass := by
  unfold activeProxyHighSum highSum
  apply sum_congr rfl
  intro q hq
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [d.active_proxy_phases_mean_correlation]
  unfold highFactor
  ring

theorem active_proxy_low_phases (f : ℕ → ℝ) {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    d.activeProxyKernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
      (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) =
      ∑ q ∈ Icc 1 (H X / t), ∫ θ, (eta (L₀ X * θ) : ℂ) *
        d.activeProxyPhasesMean f (t * q) q u θ ∂frequencyMass := by
  unfold activeProxyKernelSum
  apply sum_congr rfl
  intro q hq
  unfold activeProxyPhasesMean sourcesMean
  have hpoint (θ : ℝ) : (eta (L₀ X * θ) : ℂ) *
      ((∑ n ∈ LambertDigits.Arithmetic.Model.sample u, (f n : ℂ) * (f (n + t * q) : ℂ) *
        ePhase (θ * ((d.activeOmega (n + t * q) : ℝ) - d.activeOmega n - q))) / (u : ℂ)) =
      (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, (f n : ℂ) * (f (n + t * q) : ℂ) *
        ((eta (L₀ X * θ) : ℂ) *
          ePhase (θ * ((d.activeOmega (n + t * q) : ℝ) - d.activeOmega n - q)))) / (u : ℂ) := by
    rw [← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [hpoint]
  rw [integral_div, integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro n hn
    rw [integral_const_mul]
    congr 1
    simpa only [frequencyMass, neg_div] using
      kernel_eq_setIntegral hL
        ((d.activeOmega (n + t * q) : ℝ) - d.activeOmega n - q)
  · intro n hn
    exact (continuous_const.mul ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (continuous_ePhase.comp (continuous_id.mul continuous_const)))).continuousOn.integrableOn_Icc

theorem active_short_sources_fourier (f : ℕ → ℝ)
    (hf : ∀ n, f n = 0 ∨ f n = 1) (q : ℕ) (u : ℝ) :
    (∫ θ, d.activeProxyPhasesMean f (t * q) q u θ ∂frequencyMass) =
      ((d.activeShortSources (fun n => f n = 1) (LambertDigits.Arithmetic.Model.sample u) q).card : ℂ) / u := by
  let S := (LambertDigits.Arithmetic.Model.sample u).filter (fun n => f n = 1 ∧ f (n + t * q) = 1)
  let v : ℕ → ℤ := fun n => (d.activeOmega (n + t * q) : ℤ) - d.activeOmega n - q
  have hsum (θ : ℝ) : (∑ n ∈ LambertDigits.Arithmetic.Model.sample u,
      (f n : ℂ) * (f (n + t * q) : ℂ) * ePhase
        (θ * ((d.activeOmega (n + t * q) : ℝ) - d.activeOmega n - q))) =
      ∑ n ∈ S, ePhase (θ * (v n : ℝ)) := by
    simp only [S, sum_filter, v, Int.cast_sub, Int.cast_natCast]
    apply sum_congr rfl
    intro n hn
    rcases hf n with h₁ | h₁ <;> rcases hf (n + t * q) with h₂ | h₂ <;> simp [h₁, h₂]
  have hset : S.filter (fun n => v n = 0) =
      d.activeShortSources (fun n => f n = 1) (LambertDigits.Arithmetic.Model.sample u) q := by
    ext n
    simp only [S, mem_filter, activeShortSources, v, sub_eq_zero,
      d.active_collision_mul_gap_iff]
    tauto
  have hcount := finite_count_fourier S v
  rw [hset] at hcount
  unfold activeProxyPhasesMean sourcesMean
  simp_rw [hsum]
  rw [integral_div]
  congr 1
  rw [frequencyMass, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  exact hcount.symm

theorem active_short_mean_low_high (f : ℕ → ℝ)
    (hf : ∀ n, f n = 0 ∨ f n = 1) {X : ℝ} (hL : 4 ≤ L₀ X) (u : ℝ) :
    (d.activeShortMean (fun n => f n = 1) X u : ℂ) =
      d.activeProxyKernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
        (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) + d.activeProxyHighSum f X u := by
  have hfull : (d.activeShortMean (fun n => f n = 1) X u : ℂ) =
      ∑ q ∈ Icc 1 (H X / t),
        ∫ θ, d.activeProxyPhasesMean f (t * q) q u θ ∂frequencyMass := by
    simp only [d.active_short_sources_fourier f hf, activeShortMean,
      Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, sum_div]
  rw [hfull, d.active_proxy_low_phases f hL, d.active_proxy_high_sum_phases,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hl : Integrable (fun θ => (eta (L₀ X * θ) : ℂ) *
      d.activeProxyPhasesMean f (t * q) q u θ) frequencyMass :=
    ((Complex.continuous_ofReal.comp
      (eta_continuous.comp (continuous_const.mul continuous_id))).mul
        (d.active_proxy_phases_mean_continuous f (t * q) q u)).continuousOn.integrableOn_Icc
  have hh : Integrable (fun θ => (highWeight X θ : ℂ) *
      d.activeProxyPhasesMean f (t * q) q u θ) frequencyMass :=
    ((Complex.continuous_ofReal.comp (high_weight_continuous X)).mul
      (d.active_proxy_phases_mean_continuous f (t * q) q u)).continuousOn.integrableOn_Icc
  rw [← integral_add hl hh]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [highWeight, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_proxy_high_sum_integrable
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_short_mean_low_high
