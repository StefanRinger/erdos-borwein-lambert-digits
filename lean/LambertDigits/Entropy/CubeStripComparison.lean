import LambertDigits.Entropy.EntropyComparison
import LambertDigits.Entropy.BoundaryStrip

/-!
# A2: averaged cube-block entropy against a finite comparison partition

Geometry is described exactly by measurable real lifts of the actual
torus iterates and a cellwise diameter bound. The original cube-placement
averaging remains unchanged.
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace LambertDigits.Entropy

/-- A finite measurable observable with small dynamic cell diameters
controls averaged cube-block entropy. This theorem needs neither measure
invariance nor a spectral assumption. -/
theorem averagedCubeBlockEntropy_le_observation_of_lifts
    {q : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ)
    (V : UnitAddTorus (Fin q) → α) (hV : Measurable V)
    (L : Fin r → UnitAddTorus (Fin q) → Fin q → ℝ)
    (hL : ∀ k, Measurable (L k))
    (hquot : ∀ k x, LambertDigits.Pisot.Geometry.torusQuotient (L k x) =
      (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[k.val] x)
    (ε : Fin r → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (hdiam : ∀ k x y, V x = V y → ‖L k y - L k x‖ ≤ ε k) :
    LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ν r ≤
      LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν V +
        (q : ℝ) * Real.logb 2 J * ∑ k, 2 * (q : ℝ) * (J : ℝ) * ε k := by
  classical
  letI : NeZero J := ⟨hJ.ne'⟩
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  let μ := LambertDigits.Pisot.Geometry.cubeThetaMeasure q J
  let E : LambertDigits.Pisot.Geometry.CubeTheta q J → Fin r → Set (UnitAddTorus (Fin q)) :=
    fun θ k => {x | 1 ≤ cubeBand J (ε k) (L k x) θ}
  have hpoint (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) :
      LambertDigits.Pisot.Transfer.cubeBlockEntropy A J hJ ν θ r ≤
        LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν V +
          (q : ℝ) * Real.logb 2 J * ∑ k, (ν : Measure _).real (E θ k) := by
    have h := observationEntropy_le_partition_add_exceptionMass ν
      (fun x => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x r 0) V
      (LambertDigits.Pisot.Transfer.measurable_cubeItinerary_point A J hJ θ r) hV (E θ) (by
        intro x y k hVxy hne
        apply one_le_cubeBand_of_cubeLabel_ne J hJ (ε k) (L k x) (L k y) θ
          (hε k) (hdiam k x y hVxy)
        simpa only [hquot, LambertDigits.Pisot.Geometry.cubeItinerary, Nat.zero_add] using hne)
    rw [LambertDigits.Pisot.Transfer.cubeBlockEntropy_eq_observationEntropy]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at h
    convert h using 1
    congr 1
    exact Subsingleton.elim _ _
  have hEm (k : Fin r) : Measurable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J =>
      (ν : Measure (UnitAddTorus (Fin q))).real (E θ k)) := by
    have hjoint : Measurable (fun p : LambertDigits.Pisot.Geometry.CubeTheta q J × UnitAddTorus (Fin q) =>
        cubeBand J (ε k) (L k p.2) p.1) :=
      measurable_cubeBand
        (Ω := LambertDigits.Pisot.Geometry.CubeTheta q J × UnitAddTorus (Fin q)) (q := q)
        J (fun _ => ε k) (fun p => L k p.2) Prod.fst
        measurable_const ((hL k).comp measurable_snd) measurable_fst
    have hs : MeasurableSet {p : LambertDigits.Pisot.Geometry.CubeTheta q J × UnitAddTorus (Fin q) |
        1 ≤ cubeBand J (ε k) (L k p.2) p.1} :=
      measurableSet_le measurable_const hjoint
    exact (measurable_measure_prodMk_left
      (ν := (ν : Measure (UnitAddTorus (Fin q)))) hs).ennreal_toReal
  have hEi (k : Fin r) : Integrable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J =>
      (ν : Measure (UnitAddTorus (Fin q))).real (E θ k)) μ :=
    LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const _ _ (hEm k) 1
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have hsumI : Integrable (fun θ : LambertDigits.Pisot.Geometry.CubeTheta q J =>
      ∑ k, (ν : Measure (UnitAddTorus (Fin q))).real (E θ k)) μ :=
    integrable_finsetSum _ (fun k _ => hEi k)
  have hcost0 : 0 ≤ (q : ℝ) * Real.logb 2 J :=
    mul_nonneg (Nat.cast_nonneg q)
      (Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ J from hJ)))
  change (∫ θ, LambertDigits.Pisot.Transfer.cubeBlockEntropy A J hJ ν θ r ∂μ) ≤ _
  calc
    _ ≤ ∫ θ, LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν V +
        (q : ℝ) * Real.logb 2 J *
          ∑ k, (ν : Measure (UnitAddTorus (Fin q))).real (E θ k) ∂μ :=
      integral_mono (LambertDigits.Pisot.Transfer.integrable_cubeBlockEntropy A J hJ ν r)
        ((integrable_const _).add (hsumI.const_mul _)) hpoint
    _ = LambertDigits.Pisot.Transfer.probabilityObservationEntropy ν V +
        (q : ℝ) * Real.logb 2 J * ∑ k, ∫ θ,
          (ν : Measure (UnitAddTorus (Fin q))).real (E θ k) ∂μ := by
      rw [integral_add (integrable_const _) (hsumI.const_mul _),
        integral_const_mul, integral_finsetSum _ (fun k _ => hEi k)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hcost0
      apply sum_le_sum
      intro k _
      exact integral_cubeBand_exceptionMass_le ν J hJ (L k) (hL k) (hε k)

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.averagedCubeBlockEntropy_le_observation_of_lifts
