import LambertDigits.Binary.Foundations
import LambertDigits.Foundations.Canonical.Binary.NormalPhases
import LambertDigits.Digits.Laws.LogCircle
import LambertDigits.Digits.Laws.ScalesLog

/-!
# Consequences of the actual phase circle limit

The arguments here are independent of the coefficient construction. They
retain the original phase, the original orbit, the absolute-value convention
for words, and the logarithmically full set of scales. In particular no
average over different phases is substituted for a phase Fourier coefficient.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

theorem phasePeriod_pos {r t : ℕ} (ht : 1 ≤ t) : 0 < phasePeriod r t := by
  exact Nat.div_pos (Nat.gcd_le_right r (by omega))
    (Nat.gcd_pos_of_pos_right r (by omega))

theorem circleFourier_tendsto_of_weak {ι : Type*} {F : Filter ι}
    {μ : ι → FiniteMeasure UnitAddCircle} {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto μ F (𝓝 ν)) (k : ℤ) :
    Tendsto (fun i => circleFourier (μ i) k) F (𝓝 (circleFourier ν k)) := by
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h
    (BoundedContinuousFunction.mkOfCompact
      (⟨circlePhase k, continuous_circlePhase k⟩ : C(UnitAddCircle, ℂ)))

theorem circleFourier_phaseEmpirical (B q ψ : ℕ) (α : ℝ)
    {Y : ℝ} (hY : 0 < Y) (k : ℤ) :
    circleFourier (phaseEmpirical B q ψ α Y) k =
      phaseFourierScaleMean B q ψ α k Y := by
  rw [phaseEmpirical, circleFourier_weightedCircleEmpirical]
  unfold phaseFourierScaleMean phasePositions
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg q) hY.le)]
  push_cast
  rfl

/-- Weak convergence on the original phase gives its Fourier limit. -/
theorem phase_fourier_limit_of_weak (B q ψ : ℕ) (α : ℝ) {𝒴 : Set ℝ}
    {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto (phaseEmpirical B q ψ α) (atTop ⊓ 𝓟 𝒴) (𝓝 ν)) (k : ℤ) :
    Tendsto (phaseFourierScaleMean B q ψ α k) (atTop ⊓ 𝓟 𝒴)
      (𝓝 (circleFourier ν k)) := by
  apply (circleFourier_tendsto_of_weak h k).congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY
  exact circleFourier_phaseEmpirical B q ψ α hY k

/-- The first coefficient of the literal exponential model is nonzero. -/
theorem generalModel_first_fourier_ne_zero {c r t : ℕ}
    {d : GeneralLocalData (c ^ t)} (hm : generalModelProperties (r := r) d)
    {ψ : ℕ} (hψ : ψ < phasePeriod r t) :
    circleFourier (proxyCircleMeasure (r := r) d ψ) 1 ≠ 0 := by
  rw [((hm ψ hψ).2.2 1).2]
  exact Complex.exp_ne_zero _

/-- Nonnormality follows from the model and scale law, with no extra
correlation or arithmetic hypothesis in this final transfer. -/
theorem general_not_normal {c r t : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (d : GeneralLocalData (c ^ t))
    (hm : generalModelProperties (r := r) d) (hs : generalScaleLaw (r := r) d) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ r)
      (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) := by
  obtain ⟨𝒴, h𝒴, hlim⟩ := hs
  have hq := phasePeriod_pos (r := r) ht
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  apply not_normal_of_phase_fourier_scale_limit hB hq 0 (by norm_num : (1 : ℤ) ≠ 0)
    h𝒴 (generalModel_first_fourier_ne_zero hm hq)
  exact phase_fourier_limit_of_weak _ _ _ _ (hlim 0 hq) 1

/-- Exact conversion of the conditional dyadic word count to a bounded
sequence on the full set of positions. -/
theorem phase_word_scale_eq (B q ψ : ℕ) (α : ℝ) (L v : ℕ)
    {Y : ℝ} (hY : 0 < Y) :
    (∑ m ∈ (phasePositions q ψ Y).filter
      (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v),
        (Real.toNNReal ((q : ℝ) / Y) : ℝ)) =
      realScaleMean (fun m => if m % q = ψ ∧
        LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v then (q : ℝ) else 0) Y := by
  classical
  unfold phasePositions realScaleMean
  rw [sum_div, filter_filter, sum_filter]
  apply sum_congr rfl
  intro m hm
  rw [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg q) hY.le)]
  split_ifs <;> simp_all

theorem phase_word_log_eq (B q ψ : ℕ) (α : ℝ) (L v : ℕ) (X : ℝ) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, (if n % q = ψ ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| n = v then (q : ℝ) else 0) / (n : ℝ)) /
        Real.log X = phaseWordLogFrequency B q ψ α L v X := by
  classical
  have hI : Icc 1 ⌊X⌋₊ = Ioc 0 ⌊X⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold phaseWordLogFrequency
  rw [hI, sum_filter, div_mul_eq_mul_div, mul_sum]
  congr 1
  apply sum_congr rfl
  intro n hn
  split_ifs <;> simp_all [div_eq_mul_inv]

/-- Phase-normalized logarithmic frequencies of actual absolute-value digits
from any atomless conditional circle law on logarithmically full scales. -/
theorem phase_word_log_limit_of_weak {B : ℕ} (hB : 0 < B)
    (q ψ : ℕ) (α : ℝ) {𝒴 : Set ℝ} (h𝒴 : LogFullScaleSet 𝒴)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : Tendsto (phaseEmpirical B q ψ α) (atTop ⊓ 𝓟 𝒴) (𝓝 ν)) (L v : ℕ) :
    Tendsto (phaseWordLogFrequency B q ψ α L v) atTop
      (𝓝 (((signedCircleLaw α ν
        (circleCylinder ((v : ℝ) / (B : ℝ) ^ L)
          (((v : ℝ) + 1) / (B : ℝ) ^ L))) : ℝ≥0) : ℝ)) := by
  have hword := absolute_word_frequency_of_circle_limit hB α
    (phasePositions q ψ) (fun Y _ => Real.toNNReal ((q : ℝ) / Y)) h L v
  have hscale : Tendsto (realScaleMean (fun m => if m % q = ψ ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v then (q : ℝ) else 0))
      (atTop ⊓ 𝓟 𝒴)
      (𝓝 ((signedCircleLaw α ν
        (circleCylinder ((v : ℝ) / (B : ℝ) ^ L)
          (((v : ℝ) + 1) / (B : ℝ) ^ L)) : ℝ≥0) : ℝ)) := by
    apply hword.congr'
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
      (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY
    exact phase_word_scale_eq B q ψ α L v hY
  have hbounded (m : ℕ) :
      |if m % q = ψ ∧ LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v then (q : ℝ) else 0| ≤ q := by
    split_ifs <;> simp
  have hh := scale_to_realLogMean _ (Nat.cast_nonneg q) hbounded h𝒴 hscale
  exact hh.congr (phase_word_log_eq B q ψ α L v)

/-- The word clause of Theorem is a proved consequence, not an
independent open part of its arithmetic input.
-/
theorem general_word_law {c r t : ℕ} (hc : 2 ≤ c)
    (d : GeneralLocalData (c ^ t)) (hm : generalModelProperties (r := r) d)
    (hs : generalScaleLaw (r := r) d) : generalWordLaw (r := r) d := by
  obtain ⟨𝒴, h𝒴, hlim⟩ := hs
  intro ψ hψ L v hv
  letI : NullSingletonClass ((proxyCircleLaw (r := r) d ψ) : Measure UnitAddCircle) :=
    (hm ψ hψ).2.1
  exact phase_word_log_limit_of_weak (pow_pos (by omega : 0 < c) r)
    (phasePeriod r t) ψ _ h𝒴 (hlim ψ hψ) L v

#print axioms general_not_normal
#print axioms phase_word_log_limit_of_weak
#print axioms general_word_law

end LambertDigits.Binary
