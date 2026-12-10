import LambertDigits.Pisot.Transfer.Assumptions
import LambertDigits.Pisot.Transfer.LimitMeasureInvariance
import LambertDigits.Pisot.Transfer.CubeLimitingEntropy
import LambertDigits.Pisot.Transfer.EntropyLimitingRateTorus

/-! # The paper's complete entropy-to-torus passage

Actual dyadic laws, invariance, almost-everywhere cube boundaries,
Portmanteau, averaged block entropy, subadditivity, Fekete and ordinary
Cesaro genericity are proved here or in the imported modules.
Only the separate standard maximum-entropy characterization remains an
explicit input. Bertrand--Mathis is not used.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Transfer

theorem cluster_cube_entropy_lower_bound {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (x : UnitAddTorus (Fin q))
    (J : ℕ) (hJ : 0 < J) (hfull : CubeFullEntropy A β x J hJ)
    {ν : ProbabilityMeasure (UnitAddTorus (Fin q))}
    (hν : MapClusterPt ν atTop (dyadicOrbitLaw (matrixOrbit A x)))
    (r : ℕ) (hr : 1 ≤ r) :
    Real.logb 2 β ≤ averagedCubeBlockEntropy A J hJ ν r / (r : ℝ) := by
  let F : ProbabilityMeasure (UnitAddTorus (Fin q)) → ℝ :=
    fun ρ => averagedCubeBlockEntropy A J hJ ρ r / (r : ℝ)
  have hF : Continuous F := (continuous_averagedCubeBlockEntropy A J hJ r).div_const _
  have hcluster := hν.continuousAt_comp hF.continuousAt
  have hnonneg (Y : ℝ) : 0 ≤ F (dyadicOrbitLaw (matrixOrbit A x) Y) := by
    apply div_nonneg _ (Nat.cast_nonneg r)
    exact integral_nonneg (fun θ => cubeBlockEntropy_nonneg A J hJ _ θ r)
  have hbounded : IsBoundedUnder (· ≥ ·) atTop
      (F ∘ dyadicOrbitLaw (matrixOrbit A x)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hnonneg)
  have heq : (fun Y : ℝ =>
      (∫ θ, LambertDigits.Foundations.Entropy.empiricalNamesEntropy
        (LambertDigits.Pisot.Geometry.cubeFrameSymbols A J hJ x θ) r Y ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) / (r : ℝ))
      =ᶠ[atTop] F ∘ dyadicOrbitLaw (matrixOrbit A x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    dsimp [F, Function.comp_def]
    have ho : matrixOrbit A x =
        (fun n : ℕ => (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[n] x) := rfl
    rw [ho]
    exact congrArg (fun t : ℝ => t / (r : ℝ))
      (averagedCubeBlockEntropy_dyadicOrbitLaw A J hJ x r hY).symm
  exact (hfull r hr).trans ((Filter.liminf_congr heq).trans_le (hcluster.liminf_le hbounded))

/-- Lemma: the new weak-limit and averaged-partition argument is
fully proved. The remaining parameter is pure standard MME theory.
-/
theorem lemma_9_2_i_torus (hStandard : standardTorusMaximalEntropy)
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (x : UnitAddTorus (Fin q))
    (J : ℕ) (hJ : 0 < J) (hfull : CubeFullEntropy A β x J hJ) :
    LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit A x) := by
  apply haarGeneric_of_dyadic_cluster_laws (matrixOrbit A x)
  intro ν hν
  have hinv := torus_cluster_law_invariant A x hν
  obtain ⟨κ, hκ, hHaar, hrate⟩ := hStandard q A β hA ν hinv
  apply hHaar
  exact invariant_cube_entropy_bound_eq A J hJ ν hinv
    (cluster_cube_entropy_lower_bound A β x J hJ hfull hν) hκ (hrate J hJ)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cluster_cube_entropy_lower_bound
#print axioms LambertDigits.Pisot.Transfer.lemma_9_2_i_torus
