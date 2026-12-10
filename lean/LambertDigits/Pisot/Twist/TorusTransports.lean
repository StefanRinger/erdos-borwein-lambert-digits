import LambertDigits.Pisot.Twist.TorusMean
import LambertDigits.Pisot.Transfer.CompanionMatrix
import LambertDigits.Pisot.Transfer.TorusImages

/-! # Rational perturbations of Pisot power orbits -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry
open scoped Topology BigOperators Matrix

namespace LambertDigits.Pisot.Twist

theorem meanPeriodicApproximation_rational {β : ℝ} (hβ : IsPisot β) (r : ℚ) :
    MeanPeriodicApproximation
      (torusPowerOrbit β (r : ℝ) (pisotDegree β)) := by
  let S : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℤ :=
    companionMatrix (minpoly ℤ β)
  let v : Fin (pisotDegree β) → ℤ := pisotTraceVector hβ
  let y : ℕ → UnitAddTorus (Fin (pisotDegree β)) := fun n =>
    torusQuotient (S.map (Int.castRingHom ℝ) ^ n *ᵥ
      ((r : ℝ) • (fun i => (v i : ℝ))))
  have hy : MeanPeriodicApproximation y :=
    meanPeriodicApproximation_rational_matrix_orbit S v r
  have hreal (n : ℕ) : S.map (Int.castRingHom ℝ) ^ n *ᵥ
      ((r : ℝ) • (fun i => (v i : ℝ))) =
      (β ^ n * (r : ℝ)) • powerVector (pisotDegree β) β +
        (r : ℝ) • pisotStableSums hβ n := by
    have htrace : S.map (Int.castRingHom ℝ) ^ n *ᵥ (fun i => (v i : ℝ)) =
        β ^ n • powerVector (pisotDegree β) β + pisotStableSums hβ n :=
      LambertDigits.Pisot.Transfer.companion_pow_trace hβ n
    rw [Matrix.mulVec_smul, htrace, smul_add, smul_smul]
    congr 1
    rw [mul_comm]
  apply hy.of_tendsto_dist_zero
  have hlim : Tendsto (fun n : ℕ => ‖(r : ℝ) • pisotStableSums hβ n‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (r : ℝ))).smul
      (pisotStableSums_tendsto_zero hβ)).norm
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro n
  rw [dist_comm, LambertDigits.Pisot.Transfer.torusPowerOrbit_eq_torusQuotient]
  dsimp only [y]
  rw [hreal]
  have heq (x : Fin (pisotDegree β) → ℝ) : torusQuotient x =
      LambertDigits.Averages.MatrixCore.torusClass x := rfl
  rw [heq, heq]
  simpa only [add_sub_cancel_left] using torusClass_dist_le_norm
    ((β ^ n * (r : ℝ)) • powerVector (pisotDegree β) β +
      (r : ℝ) • pisotStableSums hβ n)
    ((β ^ n * (r : ℝ)) • powerVector (pisotDegree β) β)

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_integerTorusEndomorphism
#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_rational
