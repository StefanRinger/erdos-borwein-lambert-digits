import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly

/-! # Periodic coefficients and mean approximation

The analytic kernel estimates, bilateral Pisot identity, and Haar transport
are reused from LambertDigits.Pisot.Geometry. This module supplies the general periodic input
needed when a divisor cutoff is multiplied by a periodic integer function.
-/

noncomputable section

open Filter Finset LambertDigits.Pisot.Geometry
open scoped Topology BigOperators

namespace LambertDigits.Pisot.Geometry

theorem MeanPeriodicApproximation.add {ι : Type*} [Fintype ι]
    {e f : ℕ → UnitAddTorus ι}
    (he : MeanPeriodicApproximation e) (hf : MeanPeriodicApproximation f) :
    MeanPeriodicApproximation (fun n => e n + f n) := by
  intro ε hε
  obtain ⟨h, hh, p, hp, hep⟩ := he (ε / 2) (by positivity)
  obtain ⟨k, hk, q, hq, hfq⟩ := hf (ε / 2) (by positivity)
  have hp' : Function.Periodic p (h * k) := by
    simpa only [Nat.cast_id, Nat.mul_comm] using hp.nat_mul k
  have hq' : Function.Periodic q (h * k) := hq.nat_mul h
  refine ⟨h * k, Nat.mul_pos hh hk, fun n => p n + q n, ?_, ?_⟩
  · intro n
    exact congrArg₂ (· + ·) (hp' n) (hq' n)
  · filter_upwards [hep, hfq] with N heN hfN
    have hdist : torusMeanDistance (fun n => e n + f n)
        (fun n => p n + q n) N ≤
        torusMeanDistance e p N + torusMeanDistance f q N := by
      unfold torusMeanDistance
      rw [← add_div, ← sum_add_distrib]
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun n _ => dist_add_add_le _ _ _ _) (Nat.cast_nonneg N)
    exact hdist.trans_lt (by linarith)

/-- A vanishing pointwise distance preserves periodic mean approximation. -/
theorem MeanPeriodicApproximation.of_tendsto_dist_zero
    {ι : Type*} [Fintype ι] {x y : ℕ → UnitAddTorus ι}
    (hy : MeanPeriodicApproximation y)
    (hxy : Tendsto (fun n : ℕ => dist (x n) (y n)) atTop (𝓝 0)) :
    MeanPeriodicApproximation x := by
  have hmean : Tendsto (fun N : ℕ => torusMeanDistance x y N) atTop (𝓝 0) := by
    simpa only [torusMeanDistance, div_eq_mul_inv, mul_comm] using hxy.cesaro
  intro ε hε
  obtain ⟨h, hh, p, hp, hyp⟩ := hy (ε / 2) (by positivity)
  refine ⟨h, hh, p, hp, ?_⟩
  filter_upwards [hyp, hmean.eventually_lt_const (show 0 < ε / 2 by positivity)]
    with N hypN hxyN
  have htriangle : torusMeanDistance x p N ≤
      torusMeanDistance x y N + torusMeanDistance y p N := by
    unfold torusMeanDistance
    rw [← add_div, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun n _ => dist_triangle _ _ _) (Nat.cast_nonneg N)
  exact htriangle.trans_lt (by linarith)

end LambertDigits.Pisot.Geometry

namespace LambertDigits.Pisot.Twist

/-- One finite set of residues bounds a periodic function on all integers. -/
theorem periodic_integer_bounded (χ : ℤ → ℤ) (k : ℕ) (hk : 0 < k)
    (hχ : Function.Periodic χ (k : ℤ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℤ, |(χ n : ℝ)| ≤ K := by
  let K : ℝ := ∑ r ∈ range k, |(χ (r : ℤ) : ℝ)|
  refine ⟨K, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro n
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have hmod0 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkz)
  have hmodlt : n % (k : ℤ) < k := Int.emod_lt_of_pos n hkz
  have hnat : (n % (k : ℤ)).toNat < k := by omega
  have hcast : (((n % (k : ℤ)).toNat : ℕ) : ℤ) = n % (k : ℤ) :=
    Int.toNat_of_nonneg hmod0
  have hmod : χ (n % (k : ℤ)) = χ n := by
    rw [Int.emod_def]
    simpa only [Int.cast_id, mul_comm] using hχ.sub_int_mul_eq (n / (k : ℤ)) (x := n)
  rw [← hmod, ← hcast]
  dsimp only [K]
  exact single_le_sum (f := fun r : ℕ => |(χ (r : ℤ) : ℝ)|)
    (fun r _ => abs_nonneg (χ (r : ℤ) : ℝ)) (mem_range.mpr hnat)

/-- Bounded positive-index coefficients define an absolutely convergent series. -/
theorem hasSum_betaSeries_bounded {β : ℝ} (hβ : 1 < β)
    (u : ℕ → ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ n : ℕ, |(u n : ℝ)| ≤ K) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β u) := by
  apply hasSum_betaSeries_of_linear_bound hβ (C := K)
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (hu n).trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hnR hK)

/-- Multiplication by a bounded coefficient preserves absolute convergence. -/
theorem summable_betaSeries_mul_bounded {β : ℝ} (χ : ℤ → ℤ)
    (u : ℕ → ℤ) {K : ℝ} (hχ : ∀ n : ℤ, |(χ n : ℝ)| ≤ K)
    (hu : Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1))) :
    Summable (fun n : ℕ => ((χ (n + 1 : ℕ) * u (n + 1) : ℤ) : ℝ) /
      β ^ (n + 1)) := by
  apply (hu.norm.mul_left K).of_norm_bounded
  intro n
  rw [Int.cast_mul, mul_div_assoc, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hχ (n + 1 : ℕ)) (norm_nonneg _)

def periodicTorusApprox {β : ℝ} (hβ : IsPisot β) (π : ℤ → ℤ) :
    ℕ → UnitAddTorus (Fin (pisotDegree β)) := fun m =>
  LambertDigits.Averages.MatrixCore.torusClass (periodicBilateral
    (fun n : ℤ => (π n : ℝ)) (pisotForwardKernel β) (pisotStableSums hβ) (m : ℤ))

theorem periodicTorusApprox_periodic {β : ℝ} (hβ : IsPisot β)
    (π : ℤ → ℤ) (k : ℕ) (hπ : Function.Periodic π (k : ℤ)) :
    Function.Periodic (periodicTorusApprox hβ π) k := by
  have hπR : Function.Periodic (fun n : ℤ => (π n : ℝ)) (k : ℤ) :=
    fun n => congrArg (fun z : ℤ => (z : ℝ)) (hπ n)
  have hp := periodicBilateral_periodic (fun n : ℤ => (π n : ℝ))
    (pisotForwardKernel β) (pisotStableSums hβ) hπR
  intro m
  apply congrArg LambertDigits.Averages.MatrixCore.torusClass
  simpa only [Nat.cast_add] using hp (m : ℤ)

theorem torusPowerOrbit_periodic_eq_finiteBackwardBilateral
    {β : ℝ} (hβ : IsPisot β) (π : ℤ → ℤ)
    {K : ℝ} (hK : 0 ≤ K) (hπ : ∀ n : ℤ, |(π n : ℝ)| ≤ K) (m : ℕ) :
    torusPowerOrbit β (betaSeries β (fun n : ℕ => π n)) (pisotDegree β) m =
      LambertDigits.Averages.MatrixCore.torusClass (finiteBackwardBilateral
        (fun n : ℤ => (π n : ℝ))
        (pisotForwardKernel β) (pisotStableSums hβ) m) := by
  have hs := hasSum_betaSeries_bounded (β := β) hβ.1
    (fun n : ℕ => π (n : ℤ)) hK (fun n : ℕ => hπ (n : ℤ))
  rw [pisot_bilateral_identity_of_hasSum hβ (fun n : ℕ => π n) hs m]
  apply congrArg LambertDigits.Averages.MatrixCore.torusClass
  unfold finiteBackwardBilateral
  congr 1
  · apply tsum_congr
    intro j
    simp only [pisotForwardKernel, smul_smul, div_eq_mul_inv,
      Nat.cast_add, Nat.cast_one]
  · apply sum_congr rfl
    intro j hj
    rw [Nat.cast_sub (Nat.le_of_lt (mem_range.mp hj))]

theorem torusMeanDistance_periodic_tendsto_zero
    {β : ℝ} (hβ : IsPisot β) (π : ℤ → ℤ)
    {K : ℝ} (hK : 0 ≤ K) (hπ : ∀ n : ℤ, |(π n : ℝ)| ≤ K) :
    Tendsto (fun N : ℕ => torusMeanDistance
      (torusPowerOrbit β (betaSeries β (fun n : ℕ => π n)) (pisotDegree β))
      (periodicTorusApprox hβ π) N) atTop (𝓝 0) := by
  have he := finiteBackwardBilateral_error_tendsto_zero
    (fun n : ℤ => (π n : ℝ)) (pisotForwardKernel β) (pisotStableSums hβ)
    hK hπ (pisotStableSums_norm_summable hβ)
  have hn : Tendsto (fun m : ℕ =>
      ‖finiteBackwardBilateral (fun n : ℤ => (π n : ℝ))
        (pisotForwardKernel β) (pisotStableSums hβ) m -
      periodicBilateral (fun n : ℤ => (π n : ℝ))
        (pisotForwardKernel β) (pisotStableSums hβ) (m : ℤ)‖)
      atTop (𝓝 0) := by simpa only [norm_zero] using he.norm
  have hd : Tendsto (fun m : ℕ => dist
      (torusPowerOrbit β (betaSeries β (fun n : ℕ => π n)) (pisotDegree β) m)
      (periodicTorusApprox hβ π m)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ hn
    intro m
    rw [torusPowerOrbit_periodic_eq_finiteBackwardBilateral hβ π hK hπ m]
    exact torusClass_dist_le_norm _ _
  simpa only [torusMeanDistance, div_eq_mul_inv, mul_comm] using hd.cesaro

/-- Every periodic integer coefficient sequence gives a mean-periodic orbit. -/
theorem meanPeriodicApproximation_periodic {β : ℝ} (hβ : IsPisot β)
    (π : ℤ → ℤ) (k : ℕ) (hk : 0 < k)
    (hπ : Function.Periodic π (k : ℤ)) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (betaSeries β (fun n : ℕ => π n)) (pisotDegree β)) := by
  obtain ⟨K, hK, hbound⟩ := periodic_integer_bounded π k hk hπ
  intro ε hε
  exact ⟨k, hk, periodicTorusApprox hβ π,
    periodicTorusApprox_periodic hβ π k hπ,
    (torusMeanDistance_periodic_tendsto_zero hβ π hK hbound).eventually_lt_const hε⟩

/-- Uniform absolute-prefix approximation by periodic coefficients passes
to mean approximation of the actual Pisot power orbit. -/
theorem meanPeriodicApproximation_of_periodic_prefix_approximation
    {β : ℝ} (hβ : IsPisot β) (u : ℕ → ℤ)
    (hu : Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)))
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧ ∃ p : ℤ → ℤ,
      Function.Periodic p (k : ℤ) ∧
      ∀ X : ℕ, ∑ n ∈ Icc 1 X, |((u n - p n : ℤ) : ℝ)| ≤ δ * X) :
    MeanPeriodicApproximation
      (torusPowerOrbit β (betaSeries β u) (pisotDegree β)) := by
  intro ε hε
  let K := pisotKernelMass hβ
  have hK : 0 ≤ K := pisotKernelMass_nonneg hβ
  have hK1 : 0 < K + 1 := by linarith
  let δ := (ε / 3) / (K + 1)
  have hδ : 0 < δ := div_pos (by positivity) hK1
  obtain ⟨k, hk, p, hp, hmean⟩ := happrox δ hδ
  obtain ⟨B, hB, hpB⟩ := periodic_integer_bounded p k hk hp
  let α := betaSeries β u
  let γ := betaSeries β (fun n : ℕ => p n)
  let e := torusPowerOrbit β α (pisotDegree β)
  let x := torusPowerOrbit β γ (pisotDegree β)
  obtain ⟨h, hh, q, hq, hxq⟩ := meanPeriodicApproximation_periodic hβ p k hk hp
    (ε / 3) (by positivity)
  have hpSum := hasSum_betaSeries_bounded hβ.1 (fun n : ℕ => p n) hB
    (fun n => hpB n)
  have huSum : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α := by
    simpa only [α, betaSeries_eq_tsum_succ] using hu.hasSum
  let g : ℕ → ℤ := fun n => u n - p n
  have hsg : HasSum (fun n : ℕ => (g (n + 1) : ℝ) / β ^ (n + 1)) (α - γ) := by
    refine HasSum.congr_fun (huSum.sub hpSum) ?_
    intro n
    simp only [g, Int.cast_sub, sub_div]
  have hdist (m : ℕ) : dist (e m) (x m) =
      dist (torusPowerOrbit β (α - γ) (pisotDegree β) m) 0 := by
    have hsub : torusPowerOrbit β (α - γ) (pisotDegree β) m = e m - x m := by
      funext i
      simp only [e, x, torusPowerOrbit, Pi.sub_apply, mul_sub, AddCircle.coe_sub]
    rw [hsub, dist_eq_norm, dist_eq_norm, sub_zero]
  have hIcc (N : ℕ) (hN : 1 ≤ N) :
      (∑ m ∈ Icc 1 N, dist (e m) (x m)) ≤ (N : ℝ) * (δ * K) := by
    calc
      _ = ∑ m ∈ Icc 1 N,
          dist (torusPowerOrbit β (α - γ) (pisotDegree β) m) 0 :=
        sum_congr rfl (fun m _ => hdist m)
      _ ≤ δ * N * pisotKernelMass hβ :=
        sum_dist_pisotPowerOrbit_le_of_prefix hβ g hsg hδ.le hmean hN
      _ = _ := by dsimp only [K]; ring
  have hδK : δ * K ≤ ε / 3 := by
    calc
      δ * K ≤ δ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε / 3 := by dsimp only [δ]; exact div_mul_cancel₀ _ (ne_of_gt hK1)
  have hfirst : Tendsto (fun N : ℕ => dist (e 0) (x 0) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine ⟨h, hh, q, hq, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hfirst.eventually_lt_const (show 0 < ε / 3 by positivity), hxq] with N hN hfirstN hxqN
  have hmain := torusMeanDistance_le_of_Icc e x hIcc hN
  have htriangle : torusMeanDistance e q N ≤
      torusMeanDistance e x N + torusMeanDistance x q N := by
    unfold torusMeanDistance
    rw [← add_div, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun n _ => dist_triangle _ _ _) (Nat.cast_nonneg N)
  exact htriangle.trans_lt (by linarith)

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Geometry.MeanPeriodicApproximation.add
#print axioms LambertDigits.Pisot.Geometry.MeanPeriodicApproximation.of_tendsto_dist_zero
#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_periodic
#print axioms LambertDigits.Pisot.Twist.meanPeriodicApproximation_of_periodic_prefix_approximation
