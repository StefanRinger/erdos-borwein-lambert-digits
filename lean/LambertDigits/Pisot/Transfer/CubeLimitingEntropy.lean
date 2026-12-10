import LambertDigits.Pisot.Transfer.CubeMassEntropy
import LambertDigits.Pisot.Transfer.CubeMismatch
import LambertDigits.Pisot.Transfer.WeakTorusMean
import LambertDigits.Digits.Laws.ReflectionIntervals
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak continuity of averaged cube-block entropy

The underlying laws are genuine probability measures. Cube boundaries are
null for almost every shift even when the limiting law has atoms. The
arithmetic identity uses the original Dirac empirical law and the existing
lossless natural-number coding.
-/

noncomputable section
open Finset Real Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace LambertDigits.Pisot.Transfer

theorem finiteOrbitMeasure_real_apply {q : ℕ} (x : ℕ → UnitAddTorus (Fin q))
    (s : Finset ℕ) (E : Set (UnitAddTorus (Fin q))) :
    (finiteOrbitMeasure x s).real E =
      (s.card : ℝ)⁻¹ * ∑ n ∈ s, if x n ∈ E then (1 : ℝ) else 0 := by
  rw [finiteOrbitMeasure, measureReal_ennreal_smul_apply]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def,
    Measure.finsetSum_apply]
  rw [ENNReal.toReal_sum (fun n _ => measure_ne_top (Measure.dirac (x n)) E)]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem finiteOrbitMeasure_observation_law {q : ℕ} {α : Type*} [DecidableEq α]
    (x : ℕ → UnitAddTorus (Fin q)) (s : Finset ℕ) (hs : s.Nonempty)
    (F : UnitAddTorus (Fin q) → α) (a : α) :
    (finiteOrbitMeasure x s).real (F ⁻¹' {a}) =
      (LambertDigits.Averages.Sample.uniformOn s hs).law (fun n => F (x n)) a := by
  rw [finiteOrbitMeasure_real_apply]
  simp only [LambertDigits.Averages.Sample.law, LambertDigits.Averages.Sample.uniformOn,
    Finset.sum_filter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

theorem cubeItinerary_orbit {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ) (x : UnitAddTorus (Fin q)) (r n : ℕ) :
    LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[n] x) r 0 =
      LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ x r n := by
  funext k
  simp only [LambertDigits.Pisot.Geometry.cubeItinerary, Nat.zero_add]
  rw [Nat.add_comm n k.val, Function.iterate_add_apply]

/-- Exact entropy identity with the original dyadic sample and its lossless
natural-number names. It holds on every nonempty dyadic scale. -/
theorem cubeBlockEntropy_dyadicOrbitLaw {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (x : UnitAddTorus (Fin q))
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    cubeBlockEntropy A J hJ
      (dyadicOrbitLaw (fun n => (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[n] x) Y) θ r =
      LambertDigits.Foundations.Entropy.empiricalNamesEntropy (LambertDigits.Pisot.Geometry.cubeFrameSymbols A J hJ x θ) r Y := by
  have hs : (LambertDigits.Foundations.Entropy.positions Y).Nonempty := LambertDigits.Averages.dyadicSet_nonempty hY
  let S := LambertDigits.Averages.Sample.uniformOn (LambertDigits.Foundations.Entropy.positions Y) hs
  let F := fun n => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x r n
  let G := LambertDigits.Foundations.Entropy.name (LambertDigits.Pisot.Geometry.cubeFrameSymbols A J hJ x θ) r
  have hmass : cubeBlockMass A J hJ
      (dyadicOrbitLaw (fun n => (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[n] x) Y) θ r = S.law F := by
    funext w
    unfold cubeBlockMass
    rw [dyadicOrbitLaw_coe _ hY]
    change (finiteOrbitMeasure _ _).real
      ((fun z => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val z r 0) ⁻¹' {w}) = _
    rw [finiteOrbitMeasure_observation_law _ _ hs]
    simp only [cubeItinerary_orbit]
    rfl
  have hcode : S.H F = S.H G := by
    apply le_antisymm
    · apply S.H_le_of_determined
      intro i hi j hj h
      funext k
      apply LambertDigits.Pisot.Geometry.cubeSymbolCode_injective
      exact congrFun h k
    · apply S.H_le_of_determined
      intro i hi j hj h
      funext k
      exact congrArg LambertDigits.Pisot.Geometry.cubeSymbolCode (congrFun h k)
  rw [cubeBlockEntropy, hmass, ← LambertDigits.Averages.Sample.H_eq_finiteEntropy, hcode,
    LambertDigits.Foundations.Entropy.empirical_names_entropy_eq_sample _ _ _ hs]

theorem averagedCubeBlockEntropy_dyadicOrbitLaw {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J) (x : UnitAddTorus (Fin q))
    (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    averagedCubeBlockEntropy A J hJ
      (dyadicOrbitLaw (fun n => (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[n] x) Y) r =
      ∫ θ, LambertDigits.Foundations.Entropy.empiricalNamesEntropy (LambertDigits.Pisot.Geometry.cubeFrameSymbols A J hJ x θ) r Y
        ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J := by
  unfold averagedCubeBlockEntropy
  exact integral_congr_ae (Filter.Eventually.of_forall (fun θ =>
    cubeBlockEntropy_dyadicOrbitLaw A J hJ x θ r hY))

/-- A circle point has only countably many real lifts. -/
theorem countable_circle_coe_fibre (z : UnitAddCircle) :
    ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' {z}).Countable := by
  apply (Set.countable_range (fun n : ℤ => LambertDigits.Digits.Laws.circleRep z + (n : ℝ))).mono
  intro t ht
  have he : ((t - LambertDigits.Digits.Laws.circleRep z : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, LambertDigits.Digits.Laws.coe_circleRep]
    exact sub_eq_zero.mpr ht
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  linarith

theorem scalarShiftMeasure_circle_coe_fibre_null (J : ℕ) (z : UnitAddCircle) :
    scalarShiftMeasure J ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' {z}) = 0 := by
  have hm : MeasurableSet ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' {z}) :=
    AddCircle.measurable_mk' (measurableSet_singleton z)
  have hv := (countable_circle_coe_fibre z).measure_zero (volume : Measure ℝ)
  rw [scalarShiftMeasure, Measure.smul_apply, Measure.restrict_apply hm]
  rw [measure_mono_null Set.inter_subset_left hv, smul_zero]

theorem cubeThetaMeasure_coordinate_circle_fibre_null {q J : ℕ}
    (hJ : 0 < J) (i : Fin q) (z : UnitAddCircle) :
    LambertDigits.Pisot.Geometry.cubeThetaMeasure q J {θ | (θ.val i : UnitAddCircle) = z} = 0 := by
  have h := scalarShiftMeasure_circle_coe_fibre_null J z
  have hm : Measurable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J => θ.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  rw [← cubeThetaMeasure_map_coordinate hJ i,
    Measure.map_apply hm
      (AddCircle.measurable_mk' (measurableSet_singleton z))] at h
  exact h

/-- Fubini over the literal shift box: even an atomic source measure gives
zero mass to a fixed shifted coordinate hyperplane for almost every shift. -/
theorem ae_shifted_coordinate_fibre_null {X : Type*} [MeasurableSpace X]
    {q J : ℕ} (hJ : 0 < J) (ν : ProbabilityMeasure X)
    (F : X → UnitAddCircle) (hF : Measurable F) (i : Fin q) (c : UnitAddCircle) :
    ∀ᵐ θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J,
      (ν : Measure X) {x | F x - (θ.val i : UnitAddCircle) = c} = 0 := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  have heq (a b : UnitAddCircle) : a - b = c ↔ b = a - c := by
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp h).symm
    · intro h
      apply sub_eq_iff_eq_add.mpr
      simpa only [add_comm] using (eq_sub_iff_add_eq.mp h).symm
  have hfirst : ∀ᵐ x ∂(ν : Measure X), ∀ᵐ θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J,
      F x - (θ.val i : UnitAddCircle) ≠ c := by
    apply Filter.Eventually.of_forall
    intro x
    rw [ae_iff]
    simp only [not_not, heq]
    exact cubeThetaMeasure_coordinate_circle_fibre_null hJ i (F x - c)
  have hm : Measurable (fun p : LambertDigits.Pisot.Geometry.CubeTheta q J × X =>
      F p.2 - (p.1.val i : UnitAddCircle)) :=
    (hF.comp measurable_snd).sub (AddCircle.measurable_mk'.comp
      (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_fst))
  have hms : MeasurableSet {p : LambertDigits.Pisot.Geometry.CubeTheta q J × X |
      F p.2 - (p.1.val i : UnitAddCircle) ≠ c} :=
    (measurableSet_eq_fun hm measurable_const).compl
  have hsecond := (Measure.ae_ae_comm hms).mpr hfirst
  filter_upwards [hsecond] with θ hθ
  simpa only [ae_iff, not_not] using hθ

/-- Finite intersections of continuity sets are continuity sets. -/
theorem measure_frontier_finite_iInter_zero {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [Fintype ι] (μ : Measure X) (E : ι → Set X)
    (hE : ∀ i, μ (frontier (E i)) = 0) : μ (frontier (⋂ i, E i)) = 0 := by
  have haux (s : Finset ι) : μ (frontier (⋂ i ∈ s, E i)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have he : (⋂ j ∈ insert i s, E j) = E i ∩ (⋂ j ∈ s, E j) := by
        ext x
        simp
      rw [he]
      exact measure_mono_null (frontier_inter_subset _ _)
        (measure_union_null (measure_mono_null Set.inter_subset_left (hE i))
          (measure_mono_null Set.inter_subset_right ih))
  simpa using haux Finset.univ

theorem cubeItineraryAtom_eq_iInter_cylinder {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) (w : Fin r → Fin q → Fin J) :
    LambertDigits.Pisot.Geometry.cubeItineraryAtom A J hJ θ.val r w =
      ⋂ k : Fin r, ⋂ i : Fin q,
        (fun x : UnitAddTorus (Fin q) =>
          ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[k.val] x) i - (θ.val i : UnitAddCircle)) ⁻¹'
          LambertDigits.Digits.Laws.circleCylinder (((w k i).val : ℝ) / J) ((((w k i).val : ℝ) + 1) / J) := by
  ext x
  simp only [LambertDigits.Pisot.Geometry.mem_cubeItineraryAtom_iff, LambertDigits.Pisot.Geometry.mem_cubeAtom_iff,
    Set.mem_iInter, Set.mem_preimage, LambertDigits.Digits.Laws.circleCylinder]

theorem ae_cubeItineraryAtom_frontier_null {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ)
    (w : Fin r → Fin q → Fin J) :
    ∀ᵐ θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J,
      (ν : Measure (UnitAddTorus (Fin q)))
        (frontier (LambertDigits.Pisot.Geometry.cubeItineraryAtom A J hJ θ.val r w)) = 0 := by
  let F : Fin r → Fin q → UnitAddTorus (Fin q) → UnitAddCircle := fun k i x =>
    ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[k.val] x) i
  have hF (k : Fin r) (i : Fin q) : Continuous (F k i) :=
    (continuous_apply i).comp ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism_continuous A).iterate k.val)
  have hall : ∀ᵐ θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J, ∀ k : Fin r, ∀ i : Fin q,
      (ν : Measure _) {x | F k i x - (θ.val i : UnitAddCircle) = 0} = 0 ∧
      (ν : Measure _) {x | F k i x - (θ.val i : UnitAddCircle) =
        ((((w k i).val : ℝ) / J : ℝ) : UnitAddCircle)} = 0 ∧
      (ν : Measure _) {x | F k i x - (θ.val i : UnitAddCircle) =
        (((((w k i).val : ℝ) + 1) / J : ℝ) : UnitAddCircle)} = 0 := by
    apply ae_all_iff.mpr
    intro k
    apply ae_all_iff.mpr
    intro i
    filter_upwards
      [ae_shifted_coordinate_fibre_null hJ ν (F k i) (hF k i).measurable i 0,
       ae_shifted_coordinate_fibre_null hJ ν (F k i) (hF k i).measurable i
         ((((w k i).val : ℝ) / J : ℝ) : UnitAddCircle),
       ae_shifted_coordinate_fibre_null hJ ν (F k i) (hF k i).measurable i
         (((((w k i).val : ℝ) + 1) / J : ℝ) : UnitAddCircle)] with θ h0 ha hb
    exact ⟨h0, ha, hb⟩
  filter_upwards [hall] with θ hθ
  rw [cubeItineraryAtom_eq_iInter_cylinder A J hJ θ r w]
  apply measure_frontier_finite_iInter_zero
  intro k
  apply measure_frontier_finite_iInter_zero
  intro i
  let f : UnitAddTorus (Fin q) → UnitAddCircle := fun x => F k i x - (θ.val i : UnitAddCircle)
  have hf : Continuous f := (hF k i).sub continuous_const
  apply measure_mono_null (hf.frontier_preimage_subset _)
  apply measure_mono_null (Set.preimage_mono (LambertDigits.Digits.Laws.frontier_circleCylinder_subset _ _))
  have hset : f ⁻¹' {0, ((((w k i).val : ℝ) / J : ℝ) : UnitAddCircle),
      (((((w k i).val : ℝ) + 1) / J : ℝ) : UnitAddCircle)} =
      {x | f x = 0} ∪ ({x | f x = ((((w k i).val : ℝ) / J : ℝ) : UnitAddCircle)} ∪
        {x | f x = (((((w k i).val : ℝ) + 1) / J : ℝ) : UnitAddCircle)}) := by
    ext x
    simp
  rw [hset]
  exact measure_union_null (hθ k i).1 (measure_union_null (hθ k i).2.1 (hθ k i).2.2)

/-- Portmanteau and finite-simplex entropy continuity at a good shift. -/
theorem cubeBlockEntropy_tendsto_of_null_frontier {ι : Type*} {L : Filter ι} {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    {ν : ProbabilityMeasure (UnitAddTorus (Fin q))}
    {νs : ι → ProbabilityMeasure (UnitAddTorus (Fin q))}
    (hν : Tendsto νs L (𝓝 ν)) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ)
    (hboundary : ∀ w : Fin r → Fin q → Fin J,
      (ν : Measure (UnitAddTorus (Fin q)))
        (frontier (LambertDigits.Pisot.Geometry.cubeItineraryAtom A J hJ θ.val r w)) = 0) :
    Tendsto (fun i => cubeBlockEntropy A J hJ (νs i) θ r) L
      (𝓝 (cubeBlockEntropy A J hJ ν θ r)) := by
  have hmass : Tendsto (fun i => cubeBlockMass A J hJ (νs i) θ r) L
      (𝓝 (cubeBlockMass A J hJ ν θ r)) := by
    apply tendsto_pi_nhds.mpr
    intro w
    exact (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure _)
      (LambertDigits.Pisot.Geometry.cubeItineraryAtom A J hJ θ.val r w))).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (hboundary w))
  exact LambertDigits.Averages.continuous_finiteEntropy.continuousAt.tendsto.comp hmass

/-- The averaged block entropy is weakly continuous at every probability law,
including atomic laws. The a.e. good shifts come from the proved Fubini step. -/
theorem continuous_averagedCubeBlockEntropy {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J) (r : ℕ) :
    Continuous (fun ν : ProbabilityMeasure (UnitAddTorus (Fin q)) =>
      averagedCubeBlockEntropy A J hJ ν r) := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  apply continuous_iff_continuousAt.mpr
  intro ν
  change Tendsto (fun ρ : ProbabilityMeasure (UnitAddTorus (Fin q)) =>
      ∫ θ, cubeBlockEntropy A J hJ ρ θ r ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) (𝓝 ν)
    (𝓝 (∫ θ, cubeBlockEntropy A J hJ ν θ r ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ : LambertDigits.Pisot.Geometry.CubeTheta q J => (r : ℝ) * ((q : ℝ) * Real.logb 2 J))
  · exact Filter.Eventually.of_forall (fun ρ =>
      (measurable_cubeBlockEntropy A J hJ ρ r).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun ρ => Filter.Eventually.of_forall (fun θ => by
      change ‖cubeBlockEntropy A J hJ ρ θ r‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (cubeBlockEntropy_nonneg A J hJ ρ θ r)]
      exact cubeBlockEntropy_le A J hJ ρ θ r))
  · exact integrable_const _
  · have hgood : ∀ᵐ θ ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J, ∀ w : Fin r → Fin q → Fin J,
        (ν : Measure (UnitAddTorus (Fin q)))
          (frontier (LambertDigits.Pisot.Geometry.cubeItineraryAtom A J hJ θ.val r w)) = 0 :=
      ae_all_iff.mpr (fun w => ae_cubeItineraryAtom_frontier_null A J hJ ν r w)
    filter_upwards [hgood] with θ hθ
    exact cubeBlockEntropy_tendsto_of_null_frontier A J hJ tendsto_id θ r hθ

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cubeBlockEntropy_dyadicOrbitLaw
#print axioms LambertDigits.Pisot.Transfer.cubeThetaMeasure_coordinate_circle_fibre_null
#print axioms LambertDigits.Pisot.Transfer.ae_cubeItineraryAtom_frontier_null
#print axioms LambertDigits.Pisot.Transfer.continuous_averagedCubeBlockEntropy
