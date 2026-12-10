import LambertDigits.Divisors.PeriodicTraceFilter
import LambertDigits.Divisors.TraceBounds
import LambertDigits.Divisors.FiniteMean
import LambertDigits.Pisot.Twist.ThinTwist
import LambertDigits.Applications.Classical.PeriodicMean

/-! # The finite period mean of the scalar integral relation -/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Converse
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the completed periodic scalar
filter differs from its genuine power orbit by a vanishing circle distance.
-/
theorem periodicTraceFilter_distance_tendsto_zero {β : ℝ} (hβ : IsPisot β)
    (π : ℤ → ℤ) {P : ℕ} (hP : 0 < P) (hπ : Function.Periodic π (P : ℤ)) :
    Tendsto (fun m : ℕ => dist
      (β ^ m * betaSeries β (fun n => π (n : ℤ)) : UnitAddCircle)
      (periodicTraceFilter hβ π (m : ℤ) : UnitAddCircle)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := periodic_integer_bounded π hP hπ
  have hs := LambertDigits.Pisot.Twist.hasSum_betaSeries_periodic hβ.1 π P hP hπ
  have he := finiteBackwardTraceFilter_completion hβ π hC.le hbound
  have hh (m : ℕ) : dist
      (β ^ m * betaSeries β (fun n => π (n : ℤ)) : UnitAddCircle)
      (periodicTraceFilter hβ π (m : ℤ) : UnitAddCircle) ≤
        ‖finiteBackwardTraceFilter hβ (fun n => π (n : ℤ)) m -
          periodicTraceFilter hβ π (m : ℤ)‖ := by
    rw [finiteBackwardTraceFilter_circle hβ (fun n => π (n : ℤ)) hs m, dist_eq_norm]
    change ‖((finiteBackwardTraceFilter hβ (fun n => π (n : ℤ)) m -
      periodicTraceFilter hβ π (m : ℤ) : ℝ) : UnitAddCircle)‖ ≤ _
    exact QuotientAddGroup.norm_mk_le_norm
  exact squeeze_zero (fun _ => dist_nonneg) hh (by simpa only [norm_zero] using he.norm)

/-- `eq:pisot-trace-filter`: circle-norm means of a completed
periodic filter converge to their exact finite period mean.
-/
theorem periodicTraceFilter_mean_tendsto {β : ℝ} (hβ : IsPisot β)
    (π : ℤ → ℤ) {P : ℕ} (hP : 0 < P) (hπ : Function.Periodic π (P : ℤ)) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ Icc 1 N, ‖(periodicTraceFilter hβ π (m : ℤ) : UnitAddCircle)‖) / (N : ℝ))
      atTop (𝓝 ((∑ m ∈ range P,
        ‖(periodicTraceFilter hβ π (m : ℤ) : UnitAddCircle)‖) / (P : ℝ))) := by
  have hp : Function.Periodic
      (fun m : ℕ => ‖(periodicTraceFilter hβ π (m : ℤ) : UnitAddCircle)‖) P := by
    intro m
    dsimp only
    rw [Nat.cast_add, periodicTraceFilter_periodic hβ π hπ]
  have hh := LambertDigits.Applications.Classical.periodic_cesaro_succ_tendsto hP _ hp
    (fun _ => norm_nonneg _)
    (fun _ => (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero).trans (by norm_num))
  simpa only [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one] using hh

/-- `eq:pisot-trace-filter`: when the true scalar orbit tends to
integers, every periodic approximation has finite mean circle norm bounded
by the original fractional prefix error times the fixed trace-kernel mass.
-/
theorem periodicTraceFilter_mean_le {β x α C : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n+1) : ℝ) / β ^ (n+1)) x)
    (π : ℤ → ℤ) {P : ℕ} (hP : 0 < P) (hπ : Function.Periodic π (P : ℤ))
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hmean : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, |((u n - π (n : ℤ) : ℤ) : ℝ)| ^ α) ≤ C * N)
    (hzero : Tendsto (fun m : ℕ => ‖(β ^ m * x : UnitAddCircle)‖) atTop (𝓝 0)) :
    (∑ m ∈ range P, ‖(periodicTraceFilter hβ π (m : ℤ) : UnitAddCircle)‖) / (P : ℝ)
      ≤ C * traceFractionalKernelMass hβ α := by
  let γ := betaSeries β (fun n => π (n : ℤ))
  let F : ℕ → UnitAddCircle := fun m => (periodicTraceFilter hβ π (m : ℤ) : UnitAddCircle)
  let A : ℕ → UnitAddCircle := fun m => (β ^ m * x : UnitAddCircle)
  let B : ℕ → UnitAddCircle := fun m => (β ^ m * γ : UnitAddCircle)
  have hπs := LambertDigits.Pisot.Twist.hasSum_betaSeries_periodic hβ.1 π P hP hπ
  have hdiff : HasSum (fun n : ℕ =>
      ((u (n+1) - π ((n+1 : ℕ) : ℤ) : ℤ) : ℝ) / β ^ (n+1)) (x-γ) := by
    refine HasSum.congr_fun (hs.sub hπs) ?_
    intro n
    simp only [Int.cast_sub, sub_div]
  have hd (m : ℕ) : dist (A m) (B m) = ‖(β ^ m * (x-γ) : UnitAddCircle)‖ := by
    simp only [A, B, dist_eq_norm, mul_sub, AddCircle.coe_sub]
  have herror (N : ℕ) (hN : 1 ≤ N) :
      (∑ m ∈ Icc 1 N, dist (A m) (B m)) / (N : ℝ) ≤
        C * traceFractionalKernelMass hβ α := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    apply (div_le_iff₀ hNr).mpr
    simp_rw [hd]
    exact (sum_circleNorm_powerOrbit_le hβ (fun n => u n - π (n : ℤ)) hdiff
      hα hα1 hC hmean hN).trans_eq (by ring)
  have hc : Tendsto (fun N : ℕ =>
      (∑ m ∈ Icc 1 N, dist (B m) (F m)) / (N : ℝ)) atTop (𝓝 0) := by
    have hh := (periodicTraceFilter_distance_tendsto_zero hβ π hP hπ).comp
      (tendsto_add_atTop_nat 1)
    simpa only [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one, div_eq_mul_inv, mul_comm,
      Function.comp_apply, B, F, γ] using hh.cesaro
  have ha : Tendsto (fun N : ℕ =>
      (∑ m ∈ Icc 1 N, ‖A m‖) / (N : ℝ)) atTop (𝓝 0) := by
    have hh := hzero.comp (tendsto_add_atTop_nat 1)
    simpa only [LambertDigits.Arithmetic.Model.sum_Icc_one_eq_range_add_one, div_eq_mul_inv, mul_comm,
      Function.comp_apply, A] using hh.cesaro
  have hupper : ∀ᶠ N : ℕ in atTop,
      (∑ m ∈ Icc 1 N, ‖F m‖) / (N : ℝ) ≤
        (∑ m ∈ Icc 1 N, dist (B m) (F m)) / (N : ℝ) +
          C * traceFractionalKernelMass hβ α +
          (∑ m ∈ Icc 1 N, ‖A m‖) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have htri (m : ℕ) : ‖F m‖ ≤ dist (B m) (F m) + dist (A m) (B m) + ‖A m‖ := by
      calc
        _ = dist (F m) 0 := (dist_zero_right _).symm
        _ ≤ dist (F m) (B m) + dist (B m) 0 := dist_triangle _ _ _
        _ ≤ dist (F m) (B m) + (dist (B m) (A m) + dist (A m) 0) :=
          add_le_add le_rfl (dist_triangle _ _ _)
        _ = _ := by
          rw [dist_comm (F m) (B m), dist_comm (B m) (A m), dist_zero_right]
          ring
    have hh := div_le_div_of_nonneg_right
      (sum_le_sum (s := Icc 1 N) (fun m _ => htri m)) (Nat.cast_nonneg (α := ℝ) N)
    rw [sum_add_distrib, sum_add_distrib, add_div, add_div] at hh
    exact hh.trans (by linarith [herror N hN])
  have hlim := (hc.add_const (C * traceFractionalKernelMass hβ α)).add ha
  simp only [zero_add, add_zero] at hlim
  exact le_of_tendsto_of_tendsto (periodicTraceFilter_mean_tendsto hβ π hP hπ) hlim hupper

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.periodicTraceFilter_distance_tendsto_zero
#print axioms LambertDigits.Divisors.periodicTraceFilter_mean_tendsto
#print axioms LambertDigits.Divisors.periodicTraceFilter_mean_le
