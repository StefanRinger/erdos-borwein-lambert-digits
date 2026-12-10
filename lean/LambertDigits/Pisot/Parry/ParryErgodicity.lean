import LambertDigits.Pisot.Parry.ParryMass
import LambertDigits.Pisot.Parry.FullCylinder
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Dynamics.Ergodic.Extreme

/-!
# Ergodicity of the actual Parry measure

The proof uses Lebesgue density points and full subintervals inside shrinking
greedy cylinders. It does not use a Pisot assumption, entropy, or a symbolic
coding theorem.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LambertDigits.Pisot.Parry

/-- An affine full branch carries restricted Lebesgue measure to its length
times uniform Lebesgue measure on the unit interval. -/
theorem map_affine_full_interval {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (volume.restrict (Ico a (a + c⁻¹))).map (fun x => c * (x - a)) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ico (0 : ℝ) 1) := by
  have hmeas : Measurable (fun x : ℝ => c * (x - a)) :=
    measurable_const.mul (measurable_id.sub_const a)
  have hpre : (fun x : ℝ => c * x) ⁻¹' Ico (0 : ℝ) 1 = Ico 0 c⁻¹ := by
    rw [Set.preimage_const_mul_Ico₀ _ _ hc]
    simp only [zero_div, one_div]
  calc
    _ = ((volume.restrict (Ico (0 : ℝ) c⁻¹)).map (fun x => a + x)).map
        (fun x => c * (x - a)) := by rw [map_add_restrict_Ico]
    _ = (volume.restrict (Ico (0 : ℝ) c⁻¹)).map (fun x => c * x) := by
      rw [Measure.map_map hmeas (measurable_const_add a)]
      congr 1
      funext x
      simp only [Function.comp_apply]
      congr 1
      ring
    _ = _ := by
      rw [← hpre, ← Measure.restrict_map (measurable_const_mul c) measurableSet_Ico,
        Real.map_volume_mul_left hc.ne', Measure.restrict_smul,
        abs_of_pos (inv_pos.mpr hc)]

/-- An invariant set occupies exactly its global relative Lebesgue mass
on every full affine branch. -/
theorem invariant_set_full_interval_measure {β c a : ℝ} (hc : 0 < c)
    (m : ℕ) {s : Set ℝ} (hs : MeasurableSet s)
    (hinv : LambertDigits.Pisot.Geometry.betaMap β ⁻¹' s = s)
    (hfull : ∀ x ∈ Ico a (a + c⁻¹),
      (LambertDigits.Pisot.Geometry.betaMap β)^[m] x = c * (x - a)) :
    volume (s ∩ Ico a (a + c⁻¹)) =
      ENNReal.ofReal c⁻¹ * volume.restrict (Ico (0 : ℝ) 1) s := by
  have hmap : (volume.restrict (Ico a (a + c⁻¹))).map
        ((LambertDigits.Pisot.Geometry.betaMap β)^[m]) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ico (0 : ℝ) 1) := by
    calc
      _ = (volume.restrict (Ico a (a + c⁻¹))).map
          (fun x => c * (x - a)) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
          (s := Ico a (a + c⁻¹)) measurableSet_Ico] with x hx
        exact hfull x hx
      _ = _ := map_affine_full_interval hc a
  have hpre : (LambertDigits.Pisot.Geometry.betaMap β)^[m] ⁻¹' s = s :=
    Function.IsFixedPt.preimage_iterate hinv m
  have hmeas := (LambertDigits.Pisot.Geometry.measurable_betaMap β).iterate m
  have heq := congrArg (fun μ : Measure ℝ => μ s) hmap
  simpa only [Measure.map_apply hmeas hs, hpre, Measure.restrict_apply hs,
    Measure.smul_apply, smul_eq_mul] using heq

/-- Actual cylinder lengths are positive and tend to zero at every point
of the unit interval. -/
theorem greedyCylinder_length_tendsto_zero {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun r : ℕ =>
      greedyCylinderRight β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0) -
      greedyCylinderLeft β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0))
      atTop (𝓝[>] 0) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hpos (r : ℕ) : 0 <
      greedyCylinderRight β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0) -
      greedyCylinderLeft β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0) := by
    have hmem : x ∈ LambertDigits.Pisot.Geometry.greedyCylinder β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0) :=
      ⟨hx, rfl⟩
    rw [greedyCylinder_eq_Ico hβ0] at hmem
    exact sub_pos.mpr (hmem.1.trans_lt hmem.2)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun r : ℕ => (β ^ r)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ)
  exact squeeze_zero (fun r => (hpos r).le)
    (fun r => greedyCylinderRight_sub_left_le hβ0 r _) hinv

/-- Every point of an interval lies within its length of every other point
of that interval. -/
theorem Ico_subset_closedBall_of_mem {a b x : ℝ} (hx : x ∈ Ico a b) :
    Ico a b ⊆ Metric.closedBall x (b - a) := by
  intro y hy
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Invariance and the uniformly large full subinterval force a uniform
positive density inside a ball covering each actual greedy cylinder. -/
theorem invariant_set_density_lower {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Ico (0 : ℝ) 1) {s : Set ℝ} (hs : MeasurableSet s)
    (hinv : LambertDigits.Pisot.Geometry.betaMap β ⁻¹' s = s) (r : ℕ) :
    ENNReal.ofReal (1 / (2 * β)) * volume.restrict (Ico (0 : ℝ) 1) s ≤
      volume (s ∩ Metric.closedBall x
        (greedyCylinderRight β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0) -
          greedyCylinderLeft β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0))) /
        volume (Metric.closedBall x
          (greedyCylinderRight β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0) -
            greedyCylinderLeft β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0))) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  let w := LambertDigits.Pisot.Geometry.greedyWord β x r 0
  let a := greedyCylinderLeft β r w
  let b := greedyCylinderRight β r w
  have hxC : x ∈ LambertDigits.Pisot.Geometry.greedyCylinder β r w := ⟨hx, rfl⟩
  have hxI : x ∈ Ico a b := by
    simpa only [a, b, greedyCylinder_eq_Ico hβ0] using hxC
  have hlen : 0 < b - a := sub_pos.mpr (hxI.1.trans_lt hxI.2)
  obtain ⟨k, hsub, hlength, hfull, _honto⟩ :=
    exists_full_interval_in_greedyCylinder hβ r w ⟨x, hxC⟩
  have hmass := invariant_set_full_interval_measure
    (pow_pos hβ0 (r + k)) (r + k) hs hinv hfull
  have hle : ENNReal.ofReal ((b - a) / β) *
        volume.restrict (Ico (0 : ℝ) 1) s ≤
      volume (s ∩ Metric.closedBall x (b - a)) := by
    calc
      _ ≤ ENNReal.ofReal ((β ^ (r + k))⁻¹) *
          volume.restrict (Ico (0 : ℝ) 1) s :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hlength) le_rfl
      _ = volume (s ∩ Ico a (a + (β ^ (r + k))⁻¹)) := hmass.symm
      _ ≤ _ := measure_mono (inter_subset_inter_right s
        (hsub.trans (by
          rw [greedyCylinder_eq_Ico hβ0]
          exact Ico_subset_closedBall_of_mem hxI)))
  change _ ≤ volume (s ∩ Metric.closedBall x (b - a)) /
    volume (Metric.closedBall x (b - a))
  rw [Real.volume_closedBall]
  have hscalar : ENNReal.ofReal ((b - a) / β) /
      ENNReal.ofReal (2 * (b - a)) = ENNReal.ofReal (1 / (2 * β)) := by
    rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * (b - a))]
    congr 1
    field_simp [hβ0.ne', hlen.ne']
  calc
    _ = (ENNReal.ofReal ((b - a) / β) *
        volume.restrict (Ico (0 : ℝ) 1) s) /
        ENNReal.ofReal (2 * (b - a)) := by rw [ENNReal.mul_div_right_comm, hscalar]
    _ ≤ _ := ENNReal.div_le_div_right hle _

/-- Exact invariant measurable sets have zero or full restricted Lebesgue
measure. The proof is the density-point argument on shrinking cylinders. -/
theorem invariant_set_unitIntervalVolume_zero_or_compl_zero
    {β : ℝ} (hβ : 1 < β) {s : Set ℝ} (hs : MeasurableSet s)
    (hinv : LambertDigits.Pisot.Geometry.betaMap β ⁻¹' s = s) :
    volume.restrict (Ico (0 : ℝ) 1) s = 0 ∨
      volume.restrict (Ico (0 : ℝ) 1) sᶜ = 0 := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  by_cases hzero : volume.restrict (Ico (0 : ℝ) 1) s = 0
  · exact Or.inl hzero
  right
  have hpositive : volume (s ∩ Ico (0 : ℝ) 1) ≠ 0 := by
    simpa only [Measure.restrict_apply hs] using hzero
  have hdensity :=
    (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_measure_inter_div_of_measurableSet hs.compl
  obtain ⟨x, hx, hdx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpositive
    (Measure.absolutelyContinuous_restrict.ae_le hdensity)
  let δ : ℕ → ℝ := fun r =>
    greedyCylinderRight β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0) -
      greedyCylinderLeft β r (LambertDigits.Pisot.Geometry.greedyWord β x r 0)
  have hδ : Tendsto δ atTop (𝓝[>] 0) := greedyCylinder_length_tendsto_zero hβ hx.2
  have hball : Tendsto (fun r : ℕ => Metric.closedBall x (δ r)) atTop
      ((IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).filterAt x) := by
    apply IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
      (volume : Measure ℝ) (fun _ : ℕ => x) δ hδ
    filter_upwards [eventually_mem_of_tendsto_nhdsWithin hδ] with r hr
    simpa only [one_mul] using Metric.mem_closedBall_self (le_of_lt hr)
  have hlim : Tendsto (fun r : ℕ =>
      volume (sᶜ ∩ Metric.closedBall x (δ r)) /
        volume (Metric.closedBall x (δ r))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Set.indicator_of_notMem
      (show x ∉ sᶜ from fun hxc => hxc hx.1)] using hdx.comp hball
  have hinvc : LambertDigits.Pisot.Geometry.betaMap β ⁻¹' sᶜ = sᶜ := by
    rw [preimage_compl, hinv]
  have hmass : ENNReal.ofReal (1 / (2 * β)) *
      volume.restrict (Ico (0 : ℝ) 1) sᶜ ≤ 0 :=
    ge_of_tendsto' hlim (fun r => invariant_set_density_lower hβ hx.2 hs.compl hinvc r)
  have hfactor : ENNReal.ofReal (1 / (2 * β)) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  exact (mul_eq_zero.mp (le_antisymm hmass bot_le)).resolve_left hfactor

/-- The actual Parry measure is ergodic for every real base greater than one. -/
theorem parryMeasure_ergodic {β : ℝ} (hβ : 1 < β) :
    Ergodic (LambertDigits.Pisot.Geometry.betaMap β) (LambertDigits.Pisot.Geometry.parryMeasure β) := by
  refine { parryMeasure_measurePreserving hβ with aeconst_set := ?_ }
  intro s hs hinv
  rw [eventuallyEmptyOrUniv_iff']
  rcases invariant_set_unitIntervalVolume_zero_or_compl_zero hβ hs hinv with h | h
  · left
    exact ae_eq_empty.mpr ((parryMeasure_null_iff hβ s).mpr h)
  · right
    exact ae_eq_univ.mpr ((parryMeasure_null_iff hβ sᶜ).mpr h)

/-- An invariant measure for the beta map is concentrated on its range. -/
theorem ae_mem_unitInterval_of_betaMap_measurePreserving {β : ℝ} {μ : Measure ℝ}
    (hμ : MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) μ μ) :
    ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1 := by
  rw [ae_iff]
  change μ (Ico (0 : ℝ) 1)ᶜ = 0
  rw [← hμ.measure_preimage measurableSet_Ico.compl.nullMeasurableSet]
  have hpre : LambertDigits.Pisot.Geometry.betaMap β ⁻¹' (Ico (0 : ℝ) 1)ᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx (betaMap_mem_Ico β x)
  rw [hpre, measure_empty]

/-- Parry's formula is the unique absolutely continuous invariant probability
measure for the beta map; no Pisot or torus hypothesis is present. -/
theorem parryMeasure_eq_of_absolutelyContinuous {β : ℝ} (hβ : 1 < β)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμinv : MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) μ μ) (hμac : μ ≪ volume) :
    μ = LambertDigits.Pisot.Geometry.parryMeasure β := by
  letI : IsProbabilityMeasure (LambertDigits.Pisot.Geometry.parryMeasure β) :=
    LambertDigits.Pisot.Geometry.parryMeasure_isProbabilityMeasure hβ
  have hsupp : μ.restrict (Ico (0 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_unitInterval_of_betaMap_measurePreserving hμinv)
  have hμunit : μ ≪ volume.restrict (Ico (0 : ℝ) 1) := by
    rw [← hsupp]
    exact hμac.restrict _
  exact (parryMeasure_ergodic hβ).eq_of_absolutelyContinuous hμinv
    (hμunit.trans (unitIntervalVolume_absolutelyContinuous_parryMeasure hβ))

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.invariant_set_full_interval_measure
#print axioms LambertDigits.Pisot.Parry.greedyCylinder_length_tendsto_zero
#print axioms LambertDigits.Pisot.Parry.invariant_set_density_lower
#print axioms LambertDigits.Pisot.Parry.parryMeasure_ergodic
#print axioms LambertDigits.Pisot.Parry.parryMeasure_eq_of_absolutelyContinuous
