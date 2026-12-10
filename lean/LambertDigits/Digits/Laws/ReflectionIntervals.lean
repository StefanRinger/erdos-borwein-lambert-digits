import LambertDigits.Digits.Laws.Reflection
import Mathlib.MeasureTheory.Function.Floor

/-! # Atomless reflection on word intervals

The interval adapter for Lemma. After reflection, the two half-open
interval conventions differ only on null sets. The underlying measures
and empirical weights are not changed.
-/

open Finset Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace LambertDigits.Digits.Laws

noncomputable section

/-- The real representative law of a circle measure. -/
def representativeLaw (ν : Measure UnitAddCircle) : Measure ℝ := ν.map circleRep

/-- Reflection in real canonical representatives, for laws supported on `[0,1)`. -/
def reflectedRealLaw (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => Int.fract (-x))

theorem measurable_fract_neg : Measurable (fun x : ℝ => Int.fract (-x)) :=
  measurable_fract.comp measurable_neg

theorem representativeLaw_ae_mem (ν : Measure UnitAddCircle) :
    ∀ᵐ x ∂representativeLaw ν, x ∈ Ico (0 : ℝ) 1 := by
  apply (ae_map_iff measurable_circleRep.aemeasurable measurableSet_Ico).mpr
  exact Eventually.of_forall circleRep_mem

theorem nullSingletonClass_representativeLaw (ν : Measure UnitAddCircle) [NullSingletonClass ν] :
    NullSingletonClass (representativeLaw ν) := by
  constructor
  intro x
  rw [representativeLaw, Measure.map_apply measurable_circleRep (measurableSet_singleton x)]
  apply measure_mono_null _ (measure_singleton (x : UnitAddCircle))
  intro z hz
  have hz' : circleRep z = x := hz
  change z = (x : UnitAddCircle)
  rw [← coe_circleRep z, hz']

theorem representativeLaw_reflected (ν : Measure UnitAddCircle) :
    representativeLaw (ν.map Neg.neg) = reflectedRealLaw (representativeLaw ν) := by
  unfold representativeLaw reflectedRealLaw
  rw [Measure.map_map measurable_circleRep measurable_neg,
    Measure.map_map measurable_fract_neg measurable_circleRep]
  congr 1
  funext z
  exact circleRep_neg z

/-- Real half-open interval formula. Atomlessness removes exactly the endpoint convention. -/
theorem reflectedRealLaw_Ico (μ : Measure ℝ) [NullSingletonClass μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1) (a b : ℝ) :
    reflectedRealLaw μ (Ico a b) = μ (Ico (1-b) (1-a)) := by
  rw [reflectedRealLaw, Measure.map_apply measurable_fract_neg measurableSet_Ico]
  apply measure_congr
  filter_upwards [hs, μ.ae_ne 0, μ.ae_ne (1-a), μ.ae_ne (1-b)] with x hx hx0 hxa hxb
  apply propext
  change (Int.fract (-x) ∈ Ico a b) ↔ x ∈ Ico (1-b) (1-a)
  have hfract : Int.fract x = x := Int.fract_eq_self.mpr hx
  rw [Int.fract_neg (by rwa [hfract]), hfract]
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, lt_of_le_of_ne (by linarith) hxa⟩
  · rintro ⟨h1, h2⟩
    have hxb' : 1-b < x := lt_of_le_of_ne h1 (Ne.symm hxb)
    exact ⟨by linarith, by linarith⟩

/-- A circle interval with the canonical half-open digit convention. -/
def circleCylinder (a b : ℝ) : Set UnitAddCircle := circleRep ⁻¹' Ico a b

theorem measurableSet_circleCylinder (a b : ℝ) : MeasurableSet (circleCylinder a b) :=
  measurable_circleRep measurableSet_Ico

theorem representativeLaw_Ico (ν : Measure UnitAddCircle) (a b : ℝ) :
    representativeLaw ν (Ico a b) = ν (circleCylinder a b) :=
  Measure.map_apply measurable_circleRep measurableSet_Ico

/-- General atomless circle reflection formula for intervals. -/
theorem reflectedCircleLaw_Ico (ν : Measure UnitAddCircle) [NullSingletonClass ν] (a b : ℝ) :
    ν.map Neg.neg (circleCylinder a b) = ν (circleCylinder (1-b) (1-a)) := by
  letI := nullSingletonClass_representativeLaw ν
  rw [← representativeLaw_Ico, representativeLaw_reflected,
    reflectedRealLaw_Ico _ (representativeLaw_ae_mem ν), representativeLaw_Ico]

/-- Continuity at one point already suffices for the local frontier implication. -/
private theorem continuousAt_mem_frontier_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : X} {s : Set Y}
    (hf : ContinuousAt f x) (hx : x ∈ frontier (f ⁻¹' s)) : f x ∈ frontier s := by
  rw [frontier_eq_closure_inter_closure] at hx ⊢
  constructor
  · exact (closure_mono (image_preimage_subset f s)) (mem_closure_image hf hx.1)
  · have hx' : x ∈ closure (f ⁻¹' sᶜ) := by simpa only [preimage_compl] using hx.2
    exact (closure_mono (image_preimage_subset f sᶜ)) (mem_closure_image hf hx')

/-- The only possible boundary points are the interval endpoints and the representative cut. -/
theorem frontier_circleCylinder_subset (a b : ℝ) :
    frontier (circleCylinder a b) ⊆ {0, (a : UnitAddCircle), (b : UnitAddCircle)} := by
  intro z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  by_cases hab : a < b
  · have hf := continuousAt_mem_frontier_preimage (continuousAt_circleRep hz0) hz
    rw [frontier_Ico hab] at hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf ⊢
    rcases hf with h | h
    · right; left
      rw [← coe_circleRep z, h]
    · right; right
      rw [← coe_circleRep z, h]
  · have he : circleCylinder a b = ∅ := by simp [circleCylinder, Set.Ico_eq_empty hab]
    exact (show False by simpa only [he, frontier_empty, mem_empty_iff_false] using hz).elim

theorem measure_frontier_circleCylinder_zero (ν : Measure UnitAddCircle)
    [NullSingletonClass ν] (a b : ℝ) : ν (frontier (circleCylinder a b)) = 0 := by
  apply measure_mono_null (frontier_circleCylinder_subset a b)
  exact (Set.toFinite ({0, (a : UnitAddCircle), (b : UnitAddCircle)})).measure_zero ν

/-- Evaluation on a continuity set preserves weak convergence of finite measures.
The finite measures need not have total mass one. -/
theorem finiteMeasure_tendsto_apply_of_null_frontier {Ω ι : Type*} [Nonempty Ω]
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {L : Filter ι} {ν : FiniteMeasure Ω}
    {μ : ι → FiniteMeasure Ω} (h : Tendsto μ L (𝓝 ν)) {E : Set Ω}
    (hE : (ν : Measure Ω) (frontier E) = 0) :
    Tendsto (fun i => μ i E) L (𝓝 (ν E)) := by
  by_cases hν : ν = 0
  · subst ν
    have hm := h.mass
    simp only [FiniteMeasure.zero_mass] at hm
    have ht : Tendsto (fun i => μ i E) L (𝓝 (0 : ℝ≥0)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
        (fun _ => bot_le) (fun i => (μ i).apply_le_mass E)
    simpa using ht
  · have hn := FiniteMeasure.tendsto_normalize_of_tendsto h hν
    have hnE : (ν.normalize : Measure Ω) (frontier E) = 0 := by
      rw [ν.toMeasure_normalize_eq_of_nonzero hν, Measure.smul_apply, hE, smul_zero]
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn
      ((ProbabilityMeasure.null_iff_toMeasure_null ν.normalize _).mpr hnE)
    have hm := h.mass.mul hp
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hm

/-- Every canonical interval is a continuity set for an atomless weak limit. -/
theorem circleCylinder_tendsto {ι : Type*} {L : Filter ι}
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    {μ : ι → FiniteMeasure UnitAddCircle} (h : Tendsto μ L (𝓝 ν)) (a b : ℝ) :
    Tendsto (fun i => μ i (circleCylinder a b)) L (𝓝 (ν (circleCylinder a b))) :=
  finiteMeasure_tendsto_apply_of_null_frontier h (measure_frontier_circleCylinder_zero ν a b)

/-- The numerical complement code is `B^r-1-v`; this is the digitwise complement. -/
theorem reflectedCircleLaw_word (ν : Measure UnitAddCircle) [NullSingletonClass ν]
    {B r v : ℕ} (hB : 0 < B) (hv : v < B^r) :
    ν.map Neg.neg (circleCylinder ((v : ℝ)/(B : ℝ)^r) (((v : ℝ)+1)/(B : ℝ)^r)) =
      ν (circleCylinder (((B^r-1-v : ℕ) : ℝ)/(B : ℝ)^r)
        ((((B^r-1-v : ℕ) : ℝ)+1)/(B : ℝ)^r)) := by
  rw [reflectedCircleLaw_Ico]
  have hF : (0 : ℝ) < (B : ℝ)^r := pow_pos (by exact_mod_cast hB) r
  have hv1 : v+1 ≤ B^r := by omega
  have hcode : ((B^r-1-v : ℕ) : ℝ) = (B : ℝ)^r-1-v := by
    have heq : B^r-1-v = B^r-(v+1) := by omega
    rw [heq, Nat.cast_sub hv1]
    push_cast
    ring
  congr 2 <;> rw [hcode] <;> field_simp <;> ring

end
end LambertDigits.Digits.Laws
