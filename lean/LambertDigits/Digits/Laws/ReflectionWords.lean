import LambertDigits.Digits.Laws.ReflectionIntervals

/-!
# Word frequencies of the absolute value from the signed circle law

This conclusion uses the canonical definition `wordAt`. The finite
position sets and weights are arbitrary, so the theorem covers scales,
position phases, and natural and logarithmic averages.
-/

open Finset Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Digits.Laws

noncomputable section

theorem nullSingletonClass_signedCircleLaw (α : ℝ) (ν : FiniteMeasure UnitAddCircle)
    [NullSingletonClass (ν : Measure UnitAddCircle)] :
    NullSingletonClass (signedCircleLaw α ν : Measure UnitAddCircle) := by
  by_cases h : 0 ≤ α
  · simpa only [signedCircleLaw, if_pos h] using
      (inferInstance : NullSingletonClass (ν : Measure UnitAddCircle))
  · simpa only [signedCircleLaw, if_neg h, reflectedCircleLaw, FiniteMeasure.toMeasure_map] using
      nullSingletonClass_reflected (ν : Measure UnitAddCircle)

/-- Evaluation commutes with finite sums of finite measures. -/
theorem finiteMeasure_finsetSum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → FiniteMeasure Ω) (E : Set Ω) :
    (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [sum_insert hi, FiniteMeasure.coeFn_add, Pi.add_apply, ih]

theorem circlePointMass_apply (z : UnitAddCircle) (E : Set UnitAddCircle) :
    circlePointMass z E = if z ∈ E then 1 else 0 := by
  change ((Measure.dirac z) E).toNNReal = _
  rw [Measure.dirac_apply]
  by_cases h : z ∈ E <;> simp [h]

theorem weightedCircleEmpirical_apply (B : ℕ) (α : ℝ) (s : Finset ℕ)
    (w : ℕ → ℝ≥0) (E : Set UnitAddCircle) :
    weightedCircleEmpirical B α s w E =
      ∑ m ∈ s, if circleOrbit B α m ∈ E then w m else 0 := by
  rw [weightedCircleEmpirical, finiteMeasure_finsetSum_apply]
  apply sum_congr rfl
  intro m hm
  rw [FiniteMeasure.smul_apply, circlePointMass_apply]
  by_cases h : circleOrbit B α m ∈ E <;> simp [h]

/-- The circle interval is exactly the canonical word condition. -/
theorem circleOrbit_mem_wordCylinder {B : ℕ} (hB : 0 < B) (r v : ℕ) (α : ℝ) (m : ℕ) :
    circleOrbit B α m ∈ circleCylinder ((v : ℝ)/(B : ℝ)^r)
      (((v : ℝ)+1)/(B : ℝ)^r) ↔ LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v := by
  simpa only [circleCylinder, Set.mem_preimage, circleOrbit, circleRep_coe,
    wordCode_eq_wordAt] using
      (wordCode_eq_iff_fract_mem hB r v ((B : ℝ)^m*α)).symm

theorem weightedCircleEmpirical_apply_word {B : ℕ} (hB : 0 < B)
    (r v : ℕ) (α : ℝ) (s : Finset ℕ) (w : ℕ → ℝ≥0) :
    weightedCircleEmpirical B α s w
      (circleCylinder ((v : ℝ)/(B : ℝ)^r) (((v : ℝ)+1)/(B : ℝ)^r)) =
      ∑ m ∈ s.filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r α m = v), w m := by
  rw [weightedCircleEmpirical_apply]
  simp_rw [circleOrbit_mem_wordCylinder hB]
  rw [Finset.sum_filter]

/-- Lemma: actual absolute-value word frequencies from an atomless weak limit.
No position, residue phase, or weight is changed in this passage.
-/
theorem absolute_word_frequency_of_circle_limit {ι : Type*} {L : Filter ι}
    {B : ℕ} (hB : 0 < B) (α : ℝ) (s : ι → Finset ℕ) (w : ι → ℕ → ℝ≥0)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : Tendsto (fun i => weightedCircleEmpirical B α (s i) (w i)) L (𝓝 ν)) (r v : ℕ) :
    Tendsto (fun i =>
      ∑ m ∈ (s i).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r |α| m = v), (w i m : ℝ)) L
      (𝓝 ((signedCircleLaw α ν
        (circleCylinder ((v : ℝ)/(B : ℝ)^r) (((v : ℝ)+1)/(B : ℝ)^r)) : ℝ≥0) : ℝ)) := by
  letI := nullSingletonClass_signedCircleLaw α ν
  have hs := weightedCircleEmpirical_abs_tendsto B α s w h
  have hc := circleCylinder_tendsto hs ((v : ℝ)/(B : ℝ)^r) (((v : ℝ)+1)/(B : ℝ)^r)
  have hr := NNReal.continuous_coe.tendsto _ |>.comp hc
  simpa only [Function.comp_def, weightedCircleEmpirical_apply_word hB, NNReal.coe_sum] using hr

/-- For a negative source number, the limiting word mass is the complemented word mass. -/
theorem negative_absolute_word_frequency_of_circle_limit {ι : Type*} {L : Filter ι}
    {B : ℕ} (hB : 0 < B) {α : ℝ} (hα : α < 0)
    (s : ι → Finset ℕ) (w : ι → ℕ → ℝ≥0)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : Tendsto (fun i => weightedCircleEmpirical B α (s i) (w i)) L (𝓝 ν))
    (r v : ℕ) (hv : v < B^r) :
    Tendsto (fun i =>
      ∑ m ∈ (s i).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B r |α| m = v), (w i m : ℝ)) L
      (𝓝 ((ν (circleCylinder (((B^r-1-v : ℕ) : ℝ)/(B : ℝ)^r)
        ((((B^r-1-v : ℕ) : ℝ)+1)/(B : ℝ)^r)) : ℝ≥0) : ℝ)) := by
  have hh := absolute_word_frequency_of_circle_limit hB α s w h r v
  have heq : signedCircleLaw α ν
      (circleCylinder ((v : ℝ)/(B : ℝ)^r) (((v : ℝ)+1)/(B : ℝ)^r)) =
      ν (circleCylinder (((B^r-1-v : ℕ) : ℝ)/(B : ℝ)^r)
        ((((B^r-1-v : ℕ) : ℝ)+1)/(B : ℝ)^r)) := by
    simp only [signedCircleLaw, if_neg (not_le_of_gt hα), FiniteMeasure.coeFn_def,
      reflectedCircleLaw, FiniteMeasure.toMeasure_map]
    exact congrArg ENNReal.toNNReal (reflectedCircleLaw_word (ν : Measure UnitAddCircle) hB hv)
  rwa [heq] at hh

/-- Circle Lebesgue measure in the same weak-measure space as the empirical laws. -/
def circleLebesgue : FiniteMeasure UnitAddCircle := ⟨volume, inferInstance⟩

theorem reflectedCircleLaw_circleLebesgue : reflectedCircleLaw circleLebesgue = circleLebesgue := by
  apply FiniteMeasure.toMeasure_injective
  exact reflected_circle_volume

theorem reflectedCircleLaw_eq_circleLebesgue_iff (ν : FiniteMeasure UnitAddCircle) :
    reflectedCircleLaw ν = circleLebesgue ↔ ν = circleLebesgue := by
  constructor
  · intro h
    have hh := congrArg reflectedCircleLaw h
    rw [reflectedCircleLaw_involutive ν, reflectedCircleLaw_circleLebesgue] at hh
    exact hh
  · rintro rfl
    exact reflectedCircleLaw_circleLebesgue

/-- Uniformity and nonuniformity of the limit law are unchanged by taking the absolute value. -/
theorem signedCircleLaw_eq_circleLebesgue_iff (α : ℝ) (ν : FiniteMeasure UnitAddCircle) :
    signedCircleLaw α ν = circleLebesgue ↔ ν = circleLebesgue := by
  by_cases h : 0 ≤ α
  · simp only [signedCircleLaw, if_pos h]
  · simpa only [signedCircleLaw, if_neg h] using reflectedCircleLaw_eq_circleLebesgue_iff ν

end
end LambertDigits.Digits.Laws
