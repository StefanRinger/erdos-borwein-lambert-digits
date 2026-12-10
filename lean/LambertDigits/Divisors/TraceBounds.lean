import LambertDigits.Divisors.TraceKernel

/-! # Uniform fractional bounds for the actual scalar Pisot filter -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Converse
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the circle norm is bounded by each
positive fractional power of the absolute real representative.
-/
theorem circleNorm_le_abs_rpow (x : ℝ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ‖(x : UnitAddCircle)‖ ≤ |x| ^ α := by
  have hn : ‖(x : UnitAddCircle)‖ ≤ |x| := QuotientAddGroup.norm_mk_le_norm
  by_cases hx : |x| ≤ 1
  · exact hn.trans (Real.self_le_rpow_of_le_one (abs_nonneg x) hx hα1)
  · have hd : ‖(x : UnitAddCircle)‖ ≤ 1 :=
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero).trans (by norm_num)
    exact hd.trans (Real.one_le_rpow (le_of_not_ge hx) hα.le)

/-- `eq:pisot-trace-filter`: a finite constant controlling the
fractional first moment of both exact scalar kernel halves.
-/
def traceFractionalKernelMass {β : ℝ} (hβ : IsPisot β) (α : ℝ) : ℝ :=
  (∑' j : ℕ, ((j : ℝ) + 2) * |traceKernel hβ ((j+1 : ℕ) : ℤ)| ^ α) +
    ∑' j : ℕ, |traceKernel hβ (-(j : ℤ))| ^ α

/-- `eq:pisot-trace-filter`: the kernel constant is nonnegative.
-/
theorem traceFractionalKernelMass_nonneg {β : ℝ} (hβ : IsPisot β) (α : ℝ) :
    0 ≤ traceFractionalKernelMass hβ α := by
  unfold traceFractionalKernelMass
  positivity

/-- `eq:pisot-trace-filter`: a positive-prefix fractional moment
controls every finite-backward scalar filter before taking its circle class.
-/
theorem finiteBackwardTraceFilter_rpow_le {β α C : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ) (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hmean : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |(u n : ℝ)| ^ α ≤ C * N)
    (m : ℕ) :
    |finiteBackwardTraceFilter hβ u m| ^ α ≤
      (∑' j : ℕ, |(u (m+j+1) : ℝ)| ^ α *
        |traceKernel hβ ((j+1 : ℕ) : ℤ)| ^ α) +
      ∑ j ∈ range m, |(u (m-j) : ℝ)| ^ α *
        |traceKernel hβ (-(j : ℤ))| ^ α := by
  let F : ℝ := ∑' j : ℕ, traceKernel hβ ((j+1 : ℕ) : ℤ) * (u (m+j+1) : ℝ)
  let G : ℝ := ∑ j ∈ range m, traceKernel hβ (-(j : ℤ)) * (u (m-j) : ℝ)
  have hs : Summable (fun j : ℕ =>
      ‖traceKernel hβ ((j+1 : ℕ) : ℤ) * (u (m+j+1) : ℝ)‖ ^ α) := by
    have hh := summable_forward_convolution
      (fun n => Real.rpow_nonneg (abs_nonneg (u n : ℝ)) α)
      hC hmean (fun j => Real.rpow_nonneg (abs_nonneg _) α)
      (traceKernel_forward_weighted hβ hα) m
    simpa only [Real.norm_eq_abs, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm] using hh
  have hF := norm_tsum_rpow_le
    (fun j : ℕ => traceKernel hβ ((j+1 : ℕ) : ℤ) * (u (m+j+1) : ℝ)) hα hα1 hs
  have hG := norm_sum_rpow_le (range m)
    (fun j : ℕ => traceKernel hβ (-(j : ℤ)) * (u (m-j) : ℝ)) hα hα1
  rw [finiteBackwardTraceFilter_eq]
  change |F + G| ^ α ≤ _
  calc
    _ ≤ (|F| + |G|) ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hα.le
    _ ≤ |F| ^ α + |G| ^ α :=
      Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα.le hα1
    _ ≤ _ := by
      apply add_le_add
      · simpa only [F, Real.norm_eq_abs, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm] using hF
      · simpa only [G, Real.norm_eq_abs, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm] using hG

/-- `eq:pisot-trace-filter`: the genuine scalar orbit has a
uniform circle-norm prefix bound from the coefficient fractional moment.
-/
theorem sum_circleNorm_powerOrbit_le {β x α C : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n+1) : ℝ) / β ^ (n+1)) x)
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hmean : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |(u n : ℝ)| ^ α ≤ C * N)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ m ∈ Icc 1 N, ‖(β ^ m * x : UnitAddCircle)‖) ≤
      C * N * traceFractionalKernelMass hβ α := by
  have hpoint (m : ℕ) : ‖(β ^ m * x : UnitAddCircle)‖ ≤
      (∑' j : ℕ, |(u (m+j+1) : ℝ)| ^ α *
        |traceKernel hβ ((j+1 : ℕ) : ℤ)| ^ α) +
      ∑ j ∈ range m, |(u (m-j) : ℝ)| ^ α *
        |traceKernel hβ (-(j : ℤ))| ^ α := by
    rw [finiteBackwardTraceFilter_circle hβ u hs m]
    exact (circleNorm_le_abs_rpow _ hα hα1).trans
      (finiteBackwardTraceFilter_rpow_le hβ u hα hα1 hC hmean m)
  calc
    _ ≤ ∑ m ∈ Icc 1 N,
        ((∑' j : ℕ, |(u (m+j+1) : ℝ)| ^ α *
          |traceKernel hβ ((j+1 : ℕ) : ℤ)| ^ α) +
        ∑ j ∈ range m, |(u (m-j) : ℝ)| ^ α *
          |traceKernel hβ (-(j : ℤ))| ^ α) := sum_le_sum (fun m _ => hpoint m)
    _ = (∑ m ∈ Icc 1 N, ∑' j : ℕ, |(u (m+j+1) : ℝ)| ^ α *
          |traceKernel hβ ((j+1 : ℕ) : ℤ)| ^ α) +
        ∑ m ∈ Icc 1 N, ∑ j ∈ range m, |(u (m-j) : ℝ)| ^ α *
          |traceKernel hβ (-(j : ℤ))| ^ α := sum_add_distrib
    _ ≤ C * N * (∑' j : ℕ, ((j : ℝ) + 2) *
          |traceKernel hβ ((j+1 : ℕ) : ℤ)| ^ α) +
        C * N * ∑' j : ℕ, |traceKernel hβ (-(j : ℤ))| ^ α :=
      add_le_add
        (sum_forward_convolution_le (fun n => Real.rpow_nonneg (abs_nonneg _) α)
          hC hmean (fun j => Real.rpow_nonneg (abs_nonneg _) α)
          (traceKernel_forward_weighted hβ hα) hN)
        (sum_backward_convolution_le (fun n => Real.rpow_nonneg (abs_nonneg _) α)
          hC hmean (fun j => Real.rpow_nonneg (abs_nonneg _) α)
          (kernel_summable_of_weighted (fun j => Real.rpow_nonneg (abs_nonneg _) α)
            (traceKernel_backward_weighted hβ hα)) N)
    _ = _ := by unfold traceFractionalKernelMass; ring

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.circleNorm_le_abs_rpow
#print axioms LambertDigits.Divisors.traceFractionalKernelMass_nonneg
#print axioms LambertDigits.Divisors.finiteBackwardTraceFilter_rpow_le
#print axioms LambertDigits.Divisors.sum_circleNorm_powerOrbit_le
