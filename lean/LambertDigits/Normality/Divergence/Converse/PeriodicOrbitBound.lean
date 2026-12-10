import LambertDigits.Normality.Divergence.Converse.PeriodicKernels

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), the actual matrix orbit has a uniform fractional coefficient-prefix bound. -/
theorem sum_dist_matrixOrbit_le_of_fractional_prefix {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β α C η : ℝ}
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) (v : Fin q → ℤ)
    (u : ℕ → ℤ) (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C)
    (hmean : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |(u n : ℝ)| ^ η ≤ C * N)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ Icc 1 N, dist
      (matrixOrbit A (torusQuotient (α • expandingPart A β v)) m) 0) ≤
      C * N * matrixFractionalKernelMass hA D v η := by
  let a := matrixForwardKernel A β v
  let b := matrixStableKernel hA D v
  let f : ℕ → ℝ := fun n => |(u n : ℝ)| ^ η
  have hf (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (abs_nonneg _) _
  have ha : Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖a j‖ ^ η) :=
    matrixForwardKernel_fractional_summable A hA.1 hη v
  have hb : Summable (fun j : ℕ => ‖b j‖ ^ η) :=
    kernel_summable_of_weighted (fun j => Real.rpow_nonneg (norm_nonneg _) _)
      (matrixStableKernel_fractional_summable hA D hη v)
  have hpoint (m : ℕ) : dist
      (matrixOrbit A (torusQuotient (α • expandingPart A β v)) m) 0 ≤
      (∑' j : ℕ, f (m + j + 1) * ‖a j‖ ^ η) +
        ∑ j ∈ range m, f (m - j) * ‖b j‖ ^ η := by
    let F : Fin q → ℝ := ∑' j : ℕ, (u (m + j + 1) : ℝ) • a j
    let G : Fin q → ℝ := ∑ j ∈ range m, (u (m - j) : ℝ) • b j
    have hfrac : Summable (fun j : ℕ => ‖(u (m + j + 1) : ℝ) • a j‖ ^ η) := by
      simpa only [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using
        summable_forward_convolution hf hC hmean (fun j => Real.rpow_nonneg (norm_nonneg _) _) ha m
    have hFn : ‖F‖ ^ η ≤ ∑' j : ℕ, f (m + j + 1) * ‖a j‖ ^ η := by
      simpa only [f, norm_smul, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using
        norm_tsum_rpow_le (fun j => (u (m + j + 1) : ℝ) • a j) hη hη1 hfrac
    have hGn : ‖G‖ ^ η ≤ ∑ j ∈ range m, f (m - j) * ‖b j‖ ^ η := by
      simpa only [f, norm_smul, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using
        norm_sum_rpow_le (range m) (fun j => (u (m - j) : ℝ) • b j) hη hη1
    have hident : bilateralFullPoint β u (expandingPart A β v)
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j)
          (D.stableProjection (intVectorCast v))) m = F - G := by
      unfold bilateralFullPoint bilateralForwardScalar F G
      rw [← (summable_bilateralForwardScalar_of_hasSum (by linarith [hA.1] : β ≠ 0) u hs m).tsum_smul_const]
      congr 1
      apply tsum_congr
      intro j
      simp only [a, matrixForwardKernel, smul_smul, div_eq_mul_inv]
    rw [matrix_fullPoint_quotient hA D v u hs m, hident]
    have hz : torusClass (0 : Fin q → ℝ) = (0 : UnitAddTorus (Fin q)) := rfl
    have hquot : dist (torusClass (F - G)) 0 ≤ ‖F - G‖ ^ η := by
      simpa only [hz, sub_zero] using torusClass_dist_le_norm_rpow (F - G) 0 hη hη1
    exact hquot.trans ((Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le F G) hη.le).trans
      ((Real.rpow_add_le_add_rpow (norm_nonneg F) (norm_nonneg G) hη.le hη1).trans
        (add_le_add hFn hGn)))
  calc
    _ ≤ ∑ m ∈ Icc 1 N, ((∑' j : ℕ, f (m + j + 1) * ‖a j‖ ^ η) +
        ∑ j ∈ range m, f (m - j) * ‖b j‖ ^ η) := sum_le_sum (fun m _ => hpoint m)
    _ = (∑ m ∈ Icc 1 N, ∑' j : ℕ, f (m + j + 1) * ‖a j‖ ^ η) +
        ∑ m ∈ Icc 1 N, ∑ j ∈ range m, f (m - j) * ‖b j‖ ^ η := sum_add_distrib
    _ ≤ C * N * (∑' j : ℕ, ((j : ℝ) + 2) * ‖a j‖ ^ η) +
        C * N * ∑' j : ℕ, ‖b j‖ ^ η :=
      add_le_add (sum_forward_convolution_le hf hC hmean
        (fun j => Real.rpow_nonneg (norm_nonneg _) _) ha hN)
        (sum_backward_convolution_le hf hC hmean
          (fun j => Real.rpow_nonneg (norm_nonneg _) _) hb N)
    _ = _ := by unfold matrixFractionalKernelMass a b; ring

#check @sum_dist_matrixOrbit_le_of_fractional_prefix
#print axioms sum_dist_matrixOrbit_le_of_fractional_prefix
end LambertDigits.Normality.Divergence.Converse
