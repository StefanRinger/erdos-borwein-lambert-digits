import LambertDigits.Normality.Divergence.Converse.PeriodicKernels
import LambertDigits.Pisot.Transfer.BilateralTruncation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # The scalar Pisot trace kernel

The first companion coordinate identifies the bilateral matrix filter with
its scalar expanding and contracting coefficients. Integer bases are included.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: the first real companion coordinate.
-/
def firstCoordinate {β : ℝ} (hβ : IsPisot β) : Fin (pisotDegree β) :=
  ⟨0, pisotDegree_pos hβ⟩

/-- `thm:pisot-large-divisors`: the genuine bilateral scalar trace
kernel, with the negative trace of the other conjugates on nonpositive indices.
-/
def traceKernel {β : ℝ} (hβ : IsPisot β) (i : ℤ) : ℝ :=
  if 0 < i then β ^ (-i) else
    -(pisotStableSums hβ (-i).toNat (firstCoordinate hβ))

/-- `thm:pisot-large-divisors`: the positive kernel is the exact
geometric coefficient of the scalar power series.
-/
theorem traceKernel_pos {β : ℝ} (hβ : IsPisot β) {n : ℕ} (hn : 0 < n) :
    traceKernel hβ (n : ℤ) = (β ^ n)⁻¹ := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  unfold traceKernel
  rw [if_pos hnZ, zpow_neg, zpow_natCast]

/-- `thm:pisot-large-divisors`: the nonpositive kernel consists
of the contracting conjugate power sums.
-/
theorem traceKernel_nonpos {β : ℝ} (hβ : IsPisot β) (n : ℕ) :
    traceKernel hβ (-(n : ℤ)) =
      -(pisotStableSums hβ n (firstCoordinate hβ)) := by
  simp [traceKernel]

/-- `thm:pisot-large-divisors`: every positive coefficient of
the bilateral kernel is strictly positive.
-/
theorem traceKernel_pos_pos {β : ℝ} (hβ : IsPisot β) {n : ℕ} (hn : 0 < n) :
    0 < traceKernel hβ (n : ℤ) := by
  rw [traceKernel_pos hβ hn]
  have hβ0 : 0 < β := by linarith [hβ.1]
  positivity

/-- `thm:pisot-large-divisors`: a scalar contracting coordinate
inherits the proved exponential decay of the complete companion kernel.
-/
theorem traceKernel_backward_decay {β : ℝ} (hβ : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, |traceKernel hβ (-(n : ℤ))| ≤ C * ρ ^ n := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := pisotStableSums_exponential_decay hβ
  refine ⟨C, hC, ρ, hρ0, hρ1, fun n => ?_⟩
  rw [traceKernel_nonpos, abs_neg]
  exact (norm_le_pi_norm (pisotStableSums hβ n) (firstCoordinate hβ)).trans (hb n)

/-- `thm:pisot-large-divisors`: the positive half of the kernel
has a finite fractional first moment for every positive exponent.
-/
theorem traceKernel_forward_weighted {β α : ℝ} (hβ : IsPisot β) (hα : 0 < α) :
    Summable (fun n : ℕ => ((n : ℝ) + 2) *
      |traceKernel hβ ((n + 1 : ℕ) : ℤ)| ^ α) := by
  have hβ0 : 0 < β := by linarith [hβ.1]
  have hh := LambertDigits.Normality.Divergence.Converse.weighted_fractional_kernel_summable
    (fun n : ℕ => traceKernel hβ ((n + 1 : ℕ) : ℤ))
    (inv_nonneg.mpr hβ0.le) (inv_nonneg.mpr hβ0.le)
    (inv_lt_one_of_one_lt₀ hβ.1) hα (fun n => ?_)
  · simpa only [Real.norm_eq_abs] using hh
  · rw [traceKernel_pos hβ (by omega), Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_pow, pow_succ]
    ring_nf
    rfl

/-- `thm:pisot-large-divisors`: the nonpositive half also has a
finite fractional first moment, including the coefficient at zero.
-/
theorem traceKernel_backward_weighted {β α : ℝ} (hβ : IsPisot β) (hα : 0 < α) :
    Summable (fun n : ℕ => ((n : ℝ) + 2) *
      |traceKernel hβ (-(n : ℤ))| ^ α) := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := traceKernel_backward_decay hβ
  simpa only [Real.norm_eq_abs] using
    LambertDigits.Normality.Divergence.Converse.weighted_fractional_kernel_summable
      (fun n : ℕ => traceKernel hβ (-(n : ℤ))) hC.le hρ0.le hρ1 hα hb

/-- `thm:pisot-large-divisors`: the exact bilateral kernel has
a finite fractional first moment over all integer indices.
-/
theorem traceKernel_weighted_summable {β α : ℝ} (hβ : IsPisot β) (hα : 0 < α) :
    Summable (fun i : ℤ => (1 + (i.natAbs : ℝ)) * |traceKernel hβ i| ^ α) := by
  have hf := traceKernel_forward_weighted hβ hα
  have hb := traceKernel_backward_weighted hβ hα
  apply Summable.of_nat_of_neg_add_one
  · apply (summable_nat_add_iff 1).mp
    convert hf using 1
    funext n
    change (1 + (((n + 1 : ℕ) : ℤ).natAbs : ℝ)) *
      |traceKernel hβ ((n + 1 : ℕ) : ℤ)| ^ α = _
    rw [Int.natAbs_natCast]
    push_cast
    ring
  · have hb' := (summable_nat_add_iff 1).mpr hb
    apply hb'.of_nonneg_of_le (fun n => by positivity)
    intro n
    change (1 + ((-((n + 1 : ℕ) : ℤ)).natAbs : ℝ)) *
      |traceKernel hβ (-((n + 1 : ℕ) : ℤ))| ^ α ≤
        (((n + 1 : ℕ) : ℝ) + 2) * |traceKernel hβ (-((n + 1 : ℕ) : ℤ))| ^ α
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (abs_nonneg _) _)

/-- `thm:pisot-large-divisors`: the scalar finite-backward filter
retains the actual power-series value rather than an abstract orbit point.
-/
def finiteBackwardTraceFilter {β : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ) (m : ℕ) : ℝ :=
  bilateralForwardScalar β u m -
    ∑ j ∈ range m, (u (m-j) : ℝ) * pisotStableSums hβ j (firstCoordinate hβ)

/-- `thm:pisot-large-divisors`: exact congruence of the genuine
scalar orbit with the first coordinate of the established bilateral filter.
-/
theorem finiteBackwardTraceFilter_circle {β x : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n+1) : ℝ) / β ^ (n+1)) x) (m : ℕ) :
    (β ^ m * x : UnitAddCircle) = (finiteBackwardTraceFilter hβ u m : UnitAddCircle) := by
  have hh := congrFun (pisot_fullPoint_quotient hβ u hs m) (firstCoordinate hβ)
  simpa only [torusPowerOrbit, firstCoordinate, Nat.add_zero,
    torusQuotient, bilateralFullPoint, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, powerVector, pow_zero, mul_one, Finset.sum_apply,
    finiteBackwardTraceFilter] using hh

/-- `thm:pisot-large-divisors`: the same scalar filter written
with the bilateral trace kernel on both sides of the time index.
-/
theorem finiteBackwardTraceFilter_eq {β : ℝ} (hβ : IsPisot β)
    (u : ℕ → ℤ) (m : ℕ) :
    finiteBackwardTraceFilter hβ u m =
      (∑' j : ℕ, traceKernel hβ ((j+1 : ℕ) : ℤ) * (u (m+j+1) : ℝ)) +
        ∑ j ∈ range m, traceKernel hβ (-(j : ℤ)) * (u (m-j) : ℝ) := by
  unfold finiteBackwardTraceFilter bilateralForwardScalar
  simp only [traceKernel_pos hβ (Nat.succ_pos _), traceKernel_nonpos,
    neg_mul, Finset.sum_neg_distrib]
  congr 1
  · apply tsum_congr
    intro j
    rw [div_eq_mul_inv, mul_comm]
  · apply Finset.sum_congr rfl
    intro j hj
    ring

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.traceKernel_pos
#print axioms LambertDigits.Divisors.traceKernel_nonpos
#print axioms LambertDigits.Divisors.traceKernel_pos_pos
#print axioms LambertDigits.Divisors.traceKernel_backward_decay
#print axioms LambertDigits.Divisors.traceKernel_forward_weighted
#print axioms LambertDigits.Divisors.traceKernel_backward_weighted
#print axioms LambertDigits.Divisors.traceKernel_weighted_summable
#print axioms LambertDigits.Divisors.finiteBackwardTraceFilter_circle
#print axioms LambertDigits.Divisors.finiteBackwardTraceFilter_eq
