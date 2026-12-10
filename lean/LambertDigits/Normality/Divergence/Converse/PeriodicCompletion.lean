import LambertDigits.Normality.Divergence.Converse.PeriodicOrbitBound

noncomputable section
set_option maxHeartbeats 1000000
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), the actual periodic bilateral matrix sequence. -/
def periodicMatrixApprox {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) (v : Fin q → ℤ)
    (u : ℤ → ℤ) (m : ℕ) : UnitAddTorus (Fin q) :=
  torusClass (periodicBilateral (fun n => (u n : ℝ))
    (matrixForwardKernel A β v) (matrixStableKernel hA D v) (m : ℤ))

/-- Paper: transfer:periodic-approximation (Lemma A.10), completing both tails preserves the actual integer period. -/
theorem periodicMatrixApprox_periodic {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) (v : Fin q → ℤ)
    (u : ℤ → ℤ) {P : ℕ} (hu : Function.Periodic u (P : ℤ)) :
    Function.Periodic (periodicMatrixApprox hA D v u) P := by
  have hp := periodicBilateral_periodic (fun n => (u n : ℝ))
    (matrixForwardKernel A β v) (matrixStableKernel hA D v)
    (show Function.Periodic (fun n => (u n : ℝ)) (P : ℤ) from fun n => congrArg Int.cast (hu n))
  intro m
  apply congrArg torusClass
  simpa only [Nat.cast_add] using hp (m : ℤ)

/-- Paper: transfer:periodic-approximation (Lemma A.10), the true periodic-coefficient matrix orbit is the finite-backward expression. -/
theorem matrixOrbit_periodic_eq_finiteBackward {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (v : Fin q → ℤ) (u : ℤ → ℤ) {C : ℝ}
    (hu : ∀ n : ℤ, |(u n : ℝ)| ≤ C) (m : ℕ) :
    matrixOrbit A (matrixSeriesPoint A β v (fun n => u (n : ℤ))) m =
      torusClass (finiteBackwardBilateral (fun n => (u n : ℝ))
        (matrixForwardKernel A β v) (matrixStableKernel hA D v) m) := by
  have hs := hasSum_betaSeries_of_polynomial_bound (e := 0) hA.1
    (u := fun n => u (n : ℤ)) (C := C) (fun n _ => by simpa only [pow_zero, mul_one] using hu n)
  have hm := matrix_fullPoint_quotient hA D v (fun n => u (n : ℤ)) hs m
  change matrixOrbit A (matrixSeriesPoint A β v (fun n => u (n : ℤ))) m = _ at hm
  refine hm.trans (congrArg torusQuotient ?_)
  have hf : (∑' j : ℕ, (u ((m + j + 1 : ℕ) : ℤ) : ℝ) / β ^ (j + 1)) • expandingPart A β v =
      ∑' j : ℕ, (u ((m : ℤ) + (j : ℤ) + 1) : ℝ) • matrixForwardKernel A β v j := by
    rw [← (summable_bilateralForwardScalar_of_hasSum (by linarith [hA.1] : β ≠ 0)
      (fun n => u (n : ℤ)) hs m).tsum_smul_const]
    apply tsum_congr
    intro j
    simp only [matrixForwardKernel, smul_smul, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
  have hb : (∑ j ∈ range m, (u ((m - j : ℕ) : ℤ) : ℝ) • matrixStableKernel hA D v j) =
      ∑ j ∈ range m, (u ((m : ℤ) - (j : ℤ)) : ℝ) • matrixStableKernel hA D v j := by
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_sub (Nat.le_of_lt (mem_range.mp hj))]
  exact congrArg₂ (fun x y : Fin q → ℝ => x - y) hf hb

/-- Paper: transfer:periodic-approximation (Lemma A.10), the completed periodic matrix sequence differs from the true orbit by a vanishing Cesàro mean. -/
theorem torusMeanDistance_periodicMatrixApprox_tendsto_zero {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (v : Fin q → ℤ) (u : ℤ → ℤ)
    {P : ℕ} (hP : 0 < P) (hu : Function.Periodic u (P : ℤ)) :
    Tendsto (fun N => torusMeanDistance
      (matrixOrbit A (matrixSeriesPoint A β v (fun n => u (n : ℤ))))
      (periodicMatrixApprox hA D v u) N) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := periodic_integer_bounded u hP hu
  have hb : Summable (fun j => ‖matrixStableKernel hA D v j‖) := by
    simpa only [Real.rpow_one] using
      kernel_summable_of_weighted (fun j => Real.rpow_nonneg (norm_nonneg _) (1 : ℝ))
        (matrixStableKernel_fractional_summable hA D (by norm_num : (0 : ℝ) < 1) v)
  have he := finiteBackwardBilateral_error_tendsto_zero (fun n => (u n : ℝ))
    (matrixForwardKernel A β v) (matrixStableKernel hA D v) hC.le hbound hb
  have hn := he.norm
  simp only [norm_zero] at hn
  have hdist : Tendsto (fun m => dist
      (matrixOrbit A (matrixSeriesPoint A β v (fun n => u (n : ℤ))) m)
      (periodicMatrixApprox hA D v u m)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ hn
    intro m
    rw [matrixOrbit_periodic_eq_finiteBackward hA D v u hbound m]
    exact torusClass_dist_le_norm _ _
  simpa only [torusMeanDistance, div_eq_mul_inv, mul_comm] using hdist.cesaro

#check @periodicMatrixApprox
#print axioms periodicMatrixApprox
#check @periodicMatrixApprox_periodic
#print axioms periodicMatrixApprox_periodic
#check @matrixOrbit_periodic_eq_finiteBackward
#print axioms matrixOrbit_periodic_eq_finiteBackward
#check @torusMeanDistance_periodicMatrixApprox_tendsto_zero
#print axioms torusMeanDistance_periodicMatrixApprox_tendsto_zero
end LambertDigits.Normality.Divergence.Converse
