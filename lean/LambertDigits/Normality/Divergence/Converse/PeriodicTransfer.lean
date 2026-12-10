import LambertDigits.Normality.Divergence.Converse.PeriodicCompletion
import LambertDigits.Normality.Divergence.Converse.Assumptions

noncomputable section
set_option maxHeartbeats 1000000
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), the actual matrix orbit preserves differences. -/
theorem matrixOrbit_sub {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (x y : UnitAddTorus (Fin q)) (m : ℕ) :
    matrixOrbit A (x - y) m = matrixOrbit A x m - matrixOrbit A y m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold matrixOrbit at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_sub]

/-- Paper: transfer:periodic-approximation (Lemma A.10), fractional periodic coefficient approximation gives periodic approximation of the actual general matrix orbit. -/
theorem matrixOrbit_meanPeriodicApproximation {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (v : Fin q → ℤ) (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (uR : ℕ → ℤ → ℤ) (period : ℕ → ℕ)
    (hperiod : ∀ R, 0 < period R ∧ Function.Periodic (uR R) (period R : ℤ))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N,
      |((u n - uR R (n : ℤ) : ℤ) : ℝ)| ^ η) ≤ t R * (N : ℝ)) :
    MeanPeriodicApproximation (matrixOrbit A (matrixSeriesPoint A β v u)) := by
  obtain ⟨D⟩ := hA.exists_spectralData
  obtain ⟨C,hC,e,hgrowth⟩ := hpoly
  have hu := hasSum_betaSeries_of_polynomial_bound hA.1 hgrowth
  intro ε hε
  let K := matrixFractionalKernelMass hA D v η
  have hK : 0 ≤ K := matrixFractionalKernelMass_nonneg hA D v η
  have hK1 : 0 < K + 1 := by linarith
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨R,hR⟩ := (ht.eventually_lt_const (div_pos hε3 hK1)).exists
  have htR : 0 ≤ t R := by
    have hb := hmean R 1
    simp only [Icc_self, sum_singleton, Nat.cast_one, mul_one] at hb
    exact (Real.rpow_nonneg (abs_nonneg _) _).trans hb
  have hsmall : t R * K < ε / 3 := by
    calc
      _ ≤ t R * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) htR
      _ < ε / 3 := (lt_div_iff₀ hK1).mp hR
  obtain ⟨B,hB,hbounded⟩ := periodic_integer_bounded (uR R) (hperiod R).1 (hperiod R).2
  have hperiodSeries := hasSum_betaSeries_of_polynomial_bound (e := 0) hA.1
    (u := fun n => uR R (n : ℤ)) (C := B)
    (fun n _ => by simpa only [pow_zero,mul_one] using hbounded n)
  let α := betaSeries β u
  let γ := betaSeries β (fun n => uR R (n : ℤ))
  let eOrbit := matrixOrbit A (matrixSeriesPoint A β v u)
  let x := matrixOrbit A (matrixSeriesPoint A β v (fun n => uR R (n : ℤ)))
  let p := periodicMatrixApprox hA D v (uR R)
  let g : ℕ → ℤ := fun n => u n - uR R (n : ℤ)
  have hsg : HasSum (fun n : ℕ => (g (n + 1) : ℝ) / β ^ (n + 1)) (α - γ) := by
    refine HasSum.congr_fun (hu.sub hperiodSeries) ?_
    intro n
    simp only [g, Int.cast_sub, sub_div]
  have hpt : torusQuotient ((α - γ) • expandingPart A β v) =
      matrixSeriesPoint A β v u - matrixSeriesPoint A β v (fun n => uR R (n : ℤ)) := by
    funext i
    simp only [matrixSeriesPoint, torusQuotient, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, sub_mul, AddCircle.coe_sub, α, γ]
  have hdist (m : ℕ) : dist (eOrbit m) (x m) =
      dist (matrixOrbit A (torusQuotient ((α - γ) • expandingPart A β v)) m) 0 := by
    rw [hpt,matrixOrbit_sub]
    simp only [eOrbit,x,dist_eq_norm,sub_zero]
  have hIcc (N : ℕ) (hN : 1 ≤ N) :
      (∑ m ∈ Icc 1 N, dist (eOrbit m) (x m)) ≤ (N : ℝ) * (t R * K) := by
    simp_rw [hdist]
    exact (sum_dist_matrixOrbit_le_of_fractional_prefix hA D v g hsg hη hη1 htR
      (hmean R) hN).trans_eq (by dsimp only [K]; ring)
  have hcomplete : Tendsto (fun N => torusMeanDistance x p N) atTop (𝓝 0) :=
    torusMeanDistance_periodicMatrixApprox_tendsto_zero hA D v (uR R) (hperiod R).1 (hperiod R).2
  have hfirst : Tendsto (fun N : ℕ => dist (eOrbit 0) (x 0) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have htriangle (N : ℕ) : torusMeanDistance eOrbit p N ≤
      torusMeanDistance eOrbit x N + torusMeanDistance x p N := by
    calc
      _ ≤ (∑ n ∈ range N, (dist (eOrbit n) (x n) + dist (x n) (p n))) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (sum_le_sum (fun n _ => dist_triangle (eOrbit n) (x n) (p n))) (Nat.cast_nonneg N)
      _ = _ := by rw [sum_add_distrib, add_div]; rfl
  refine ⟨period R, (hperiod R).1, p, periodicMatrixApprox_periodic hA D v (uR R) (hperiod R).2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hfirst.eventually_lt_const hε3,
    hcomplete.eventually_lt_const hε3] with N hN hfirstN hcompleteN
  have hmain := torusMeanDistance_le_of_Icc eOrbit x hIcc hN
  exact lt_of_le_of_lt (htriangle N) (by linarith)

/-- Paper: transfer:periodic-approximation (Lemma A.10), the named general fractional transfer is fully discharged. -/
theorem fractionalPeriodicTransfer : FractionalPeriodicTransfer := by
  intro q A β hA v u hpoly η hη hη1 uR period hperiod t ht hmean
  exact matrixOrbit_meanPeriodicApproximation hA v u hpoly hη hη1 uR period hperiod t ht hmean

#check @matrixOrbit_sub
#print axioms matrixOrbit_sub
#check @matrixOrbit_meanPeriodicApproximation
#print axioms matrixOrbit_meanPeriodicApproximation
#check @fractionalPeriodicTransfer
#print axioms fractionalPeriodicTransfer
end LambertDigits.Normality.Divergence.Converse
