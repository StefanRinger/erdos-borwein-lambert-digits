import LambertDigits.Pisot.Parry.ParryMass
import LambertDigits.Pisot.Parry.CesaroWindow
import LambertDigits.Digits.Laws.Phases
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fourier tests from the unchanged greedy genericity predicate

The finite alphabet contains all actual greedy words. Their actual cylinders
partition the unit interval, and their lengths are at most `β⁻ʳ`. Constant
values on these cylinders approximate every fixed phase test uniformly.
Cylinder genericity therefore determines the Cesaro limit as the integral
against the actual Parry measure, without any integer-base substitution.
-/

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Parry

open LambertDigits.Pisot.Geometry LambertDigits.Digits.Laws

/-- A finite set containing every length-`r` actual word on the unit interval. -/
def greedyAlphabetWords (β : ℝ) (r : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun _ => range (⌊β⌋₊ + 1)

theorem greedyWord_mem_alphabet {β x : ℝ} (hβ : 0 ≤ β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (r n : ℕ) :
    greedyWord β x r n ∈ greedyAlphabetWords β r := by
  rw [greedyAlphabetWords, Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  exact Nat.lt_succ_of_le (greedyDigit_le_floor hβ ⟨hx.1, hx.2.le⟩ (n + i))

/-- The actual-cylinder step function; inadmissible words contribute zero. -/
def greedyCylinderStep (β : ℝ) (r : ℕ) (F : (Fin r → ℕ) → ℂ) (y : ℝ) : ℂ :=
  ∑ w ∈ greedyAlphabetWords β r, (greedyCylinder β r w).indicator (fun _ => F w) y

theorem greedyCylinderStep_eq {β y : ℝ} (hβ : 0 ≤ β)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) (r : ℕ) (F : (Fin r → ℕ) → ℂ) :
    greedyCylinderStep β r F y = F (greedyWord β y r 0) := by
  classical
  have hw := greedyWord_mem_alphabet hβ hy r 0
  simp only [greedyCylinderStep, Set.indicator_apply, greedyCylinder,
    Set.mem_setOf_eq, hy, true_and]
  simp [eq_comm, hw]

theorem integrable_greedyCylinderStep {β : ℝ} (hβ : 1 < β)
    (r : ℕ) (F : (Fin r → ℕ) → ℂ) :
    Integrable (greedyCylinderStep β r F) (parryMeasure β) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ
  apply integrable_finsetSum
  intro w _
  exact (integrable_const (F w)).indicator (measurableSet_greedyCylinder β r w)

theorem integral_greedyCylinderStep {β : ℝ} (hβ : 1 < β)
    (r : ℕ) (F : (Fin r → ℕ) → ℂ) :
    (∫ y, greedyCylinderStep β r F y ∂parryMeasure β) =
      ∑ w ∈ greedyAlphabetWords β r,
        F w * (((parryMeasure β).real (greedyCylinder β r w) : ℝ) : ℂ) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ
  change (∫ y, ∑ w ∈ greedyAlphabetWords β r,
    (greedyCylinder β r w).indicator (fun _ => F w) y ∂parryMeasure β) = _
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro w _
    rw [integral_indicator_const _ (measurableSet_greedyCylinder β r w)]
    simp only [Complex.real_smul, mul_comm]
  · intro w _
    exact (integrable_const (F w)).indicator (measurableSet_greedyCylinder β r w)

/-- Cylinder frequencies give the exact limit of every finite-word observable. -/
theorem tendsto_greedyCylinderStep_mean {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hg : GreedyGeneric β x)
    (r : ℕ) (F : (Fin r → ℕ) → ℂ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, greedyCylinderStep β r F ((betaMap β)^[n] x)) / (N : ℂ))
      atTop (𝓝 (∫ y, greedyCylinderStep β r F y ∂parryMeasure β)) := by
  classical
  let C (N : ℕ) (w : Fin r → ℕ) :=
    ((range N).filter fun n => greedyWord β x r n = w).card
  have hfreq (w : Fin r → ℕ) :
      Tendsto (fun N : ℕ => (C N w : ℂ) / N) atTop
        (𝓝 (((parryMeasure β).real (greedyCylinder β r w) : ℝ) : ℂ)) := by
    have hh := Complex.continuous_ofReal.tendsto
      ((parryMeasure β).real (greedyCylinder β r w)) |>.comp (hg r w)
    simpa only [Function.comp_def, greedyFrequency, Complex.ofReal_div,
      Complex.ofReal_natCast, C] using hh
  have hid (N : ℕ) :
      (∑ n ∈ range N, greedyCylinderStep β r F ((betaMap β)^[n] x)) / (N : ℂ) =
        ∑ w ∈ greedyAlphabetWords β r, F w * ((C N w : ℂ) / N) := by
    simp only [← mul_div_assoc]
    rw [← sum_div]
    congr 1
    calc
      _ = ∑ n ∈ range N, ∑ w ∈ greedyAlphabetWords β r,
          if greedyWord β x r n = w then F w else 0 := by
        apply sum_congr rfl
        intro n _
        rw [greedyCylinderStep_eq (by linarith : 0 ≤ β)
          (betaMap_iterate_mem_Ico β hx n)]
        rw [greedyWord_iterate]
        simp only [Nat.zero_add]
        simp [eq_comm, greedyWord_mem_alphabet (by linarith : 0 ≤ β) hx r n]
      _ = ∑ w ∈ greedyAlphabetWords β r, ∑ n ∈ range N,
          if greedyWord β x r n = w then F w else 0 := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro w _
        simp [C, ← sum_filter, mul_comm]
  rw [integral_greedyCylinderStep hβ]
  have hh := tendsto_finsetSum (greedyAlphabetWords β r)
    (fun w _ => (hfreq w).const_mul (F w))
  simpa only [← hid] using hh

/-- Uniform phase error from the actual cylinder interval and its left endpoint. -/
theorem norm_phaseChar_greedyCylinderStep_sub_le {β y : ℝ}
    (hβ : 0 < β) (hy : y ∈ Set.Ico (0 : ℝ) 1) (r : ℕ) (ξ : ℝ) :
    ‖phaseChar (ξ * y) -
      greedyCylinderStep β r (fun w => phaseChar (ξ * greedyCylinderLeft β r w)) y‖ ≤
      (2 * Real.pi * |ξ|) * (β ^ r)⁻¹ := by
  rw [greedyCylinderStep_eq hβ.le hy]
  have hc : y ∈ greedyCylinder β r (greedyWord β y r 0) := ⟨hy, rfl⟩
  rw [greedyCylinder_eq_Ico hβ] at hc
  have he : |y - greedyCylinderLeft β r (greedyWord β y r 0)| ≤ (β ^ r)⁻¹ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hc.1)]
    linarith [hc.2, greedyCylinderRight_sub_left_le hβ r (greedyWord β y r 0)]
  calc
    _ ≤ 2 * Real.pi * |ξ * y - ξ * greedyCylinderLeft β r (greedyWord β y r 0)| :=
      norm_phaseChar_sub_le _ _
    _ = (2 * Real.pi * |ξ|) * |y - greedyCylinderLeft β r (greedyWord β y r 0)| := by
      rw [← mul_sub, abs_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

/-- The same uniform cylinder error bounds the integral error for the exact Parry measure. -/
theorem norm_integral_phaseChar_greedyCylinderStep_sub_le {β : ℝ}
    (hβ : 1 < β) (r : ℕ) (ξ : ℝ) :
    ‖(∫ y, phaseChar (ξ * y) ∂parryMeasure β) -
      (∫ y, greedyCylinderStep β r (fun w => phaseChar (ξ * greedyCylinderLeft β r w)) y
        ∂parryMeasure β)‖ ≤ (2 * Real.pi * |ξ|) * (β ^ r)⁻¹ := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ
  have hf : Integrable (fun y => phaseChar (ξ * y)) (parryMeasure β) :=
    Integrable.of_bound
      (continuous_phaseChar.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
      (Eventually.of_forall (fun y => (norm_phaseChar (ξ * y)).le))
  rw [← integral_sub hf (integrable_greedyCylinderStep hβ r _)]
  have hh := norm_integral_le_of_norm_le_const (μ := parryMeasure β)
    (f := fun y => phaseChar (ξ * y) -
      greedyCylinderStep β r (fun w => phaseChar (ξ * greedyCylinderLeft β r w)) y)
    (C := (2 * Real.pi * |ξ|) * (β ^ r)⁻¹) ?_
  · simpa using hh
  · filter_upwards [ae_mem_unitInterval_parryMeasure β] with y hy
    exact norm_phaseChar_greedyCylinderStep_sub_le (by linarith) hy r ξ

/-- M3: greedy genericity implies convergence of every fixed real-frequency
phase test of the actual beta-map orbit to its Parry integral. -/
theorem tendsto_phaseChar_betaMap_of_greedyGeneric {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hg : GreedyGeneric β x) (ξ : ℝ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, phaseChar (ξ * ((betaMap β)^[n] x))) / (N : ℂ))
      atTop (𝓝 (∫ y, phaseChar (ξ * y) ∂parryMeasure β)) := by
  have hβ0 : 0 < β := by linarith
  have he : Tendsto (fun r : ℕ => (2 * Real.pi * |ξ|) * (β ^ r)⁻¹)
      atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
      (inv_lt_one_of_one_lt₀ hβ)
    simpa only [mul_zero, inv_pow] using hp.const_mul (2 * Real.pi * |ξ|)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr⟩ := (he.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  let F : (Fin r → ℕ) → ℂ := fun w => phaseChar (ξ * greedyCylinderLeft β r w)
  have hs := tendsto_greedyCylinderStep_mean hβ hx hg r F
  filter_upwards [(Metric.tendsto_nhds.mp hs) (ε / 3) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  have hm := norm_cesaro_sub_le_of_pointwise
    (fun n => phaseChar (ξ * ((betaMap β)^[n] x)))
    (fun n => greedyCylinderStep β r F ((betaMap β)^[n] x))
    ((2 * Real.pi * |ξ|) * (β ^ r)⁻¹)
    (fun n => norm_phaseChar_greedyCylinderStep_sub_le hβ0
      (betaMap_iterate_mem_Ico β hx n) r ξ) (by omega : 0 < N)
  have hi := norm_integral_phaseChar_greedyCylinderStep_sub_le hβ r ξ
  have htriangle := dist_triangle
    ((∑ n ∈ range N, phaseChar (ξ * ((betaMap β)^[n] x))) / (N : ℂ))
    ((∑ n ∈ range N, greedyCylinderStep β r F ((betaMap β)^[n] x)) / (N : ℂ))
    (∫ y, phaseChar (ξ * y) ∂parryMeasure β)
  have htriangle' := dist_triangle
    ((∑ n ∈ range N, greedyCylinderStep β r F ((betaMap β)^[n] x)) / (N : ℂ))
    (∫ y, greedyCylinderStep β r F y ∂parryMeasure β)
    (∫ y, phaseChar (ξ * y) ∂parryMeasure β)
  rw [dist_comm (∫ y, greedyCylinderStep β r F y ∂parryMeasure β)] at htriangle'
  simp only [dist_eq_norm] at hN htriangle htriangle' ⊢
  dsimp only [F] at htriangle' hm
  linarith

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.tendsto_greedyCylinderStep_mean
#print axioms LambertDigits.Pisot.Parry.norm_integral_phaseChar_greedyCylinderStep_sub_le
#print axioms LambertDigits.Pisot.Parry.tendsto_phaseChar_betaMap_of_greedyGeneric
