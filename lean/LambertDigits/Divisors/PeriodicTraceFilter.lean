import LambertDigits.Divisors.TraceKernel

/-! # Periodic completion of the scalar Pisot trace filter -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the actual two-sided scalar filter,
with the contracting past completed at every integer time.
-/
def periodicTraceFilter {β : ℝ} (hβ : IsPisot β) (u : ℤ → ℤ) (m : ℤ) : ℝ :=
  periodicBilateral (fun n => (u n : ℝ))
    (fun j => (β ^ (j+1))⁻¹)
    (fun j => pisotStableSums hβ j (firstCoordinate hβ)) m

/-- `eq:pisot-trace-filter`: periodic completion preserves the
exact integer period.
-/
theorem periodicTraceFilter_periodic {β : ℝ} (hβ : IsPisot β)
    (u : ℤ → ℤ) {P : ℤ} (hu : Function.Periodic u P) :
    Function.Periodic (periodicTraceFilter hβ u) P :=
  periodicBilateral_periodic _ _ _ (fun n => congrArg Int.cast (hu n))

/-- `eq:pisot-trace-filter`: the scalar trace kernel is absolutely summable.
-/
theorem traceKernel_abs_summable {β : ℝ} (hβ : IsPisot β) :
    Summable (fun i : ℤ => |traceKernel hβ i|) := by
  have hh := traceKernel_weighted_summable hβ (by norm_num : (0 : ℝ) < 1)
  simp only [Real.rpow_one] at hh
  apply hh.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
  nlinarith [abs_nonneg (traceKernel hβ i), Nat.cast_nonneg (α := ℝ) i.natAbs]

/-- `eq:pisot-trace-filter`: bounded integer inputs have an
absolutely convergent bilateral scalar convolution.
-/
theorem periodicTraceFilter_summable {β : ℝ} (hβ : IsPisot β)
    (u : ℤ → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n : ℤ, |(u n : ℝ)| ≤ C) (m : ℤ) :
    Summable (fun i : ℤ => traceKernel hβ i * (u (m+i) : ℝ)) := by
  apply ((traceKernel_abs_summable hβ).mul_right C).of_norm_bounded
  intro i
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hu (m+i)) (abs_nonneg _)

/-- `eq:pisot-trace-filter`: the completed filter is precisely
the bilateral trace-kernel series, with no change of its time indices.
-/
theorem periodicTraceFilter_eq_tsum {β : ℝ} (hβ : IsPisot β)
    (u : ℤ → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n : ℤ, |(u n : ℝ)| ≤ C) (m : ℤ) :
    periodicTraceFilter hβ u m =
      ∑' i : ℤ, traceKernel hβ i * (u (m+i) : ℝ) := by
  let f : ℤ → ℝ := fun i => traceKernel hβ i * (u (m+i) : ℝ)
  have hs : Summable f := periodicTraceFilter_summable hβ u hC hu m
  have hneg : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    hs.comp_injective (neg_injective.comp Nat.cast_injective)
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + 1) := by
    intro a b hab
    exact_mod_cast add_right_cancel hab
  have hpos : Summable (fun n : ℕ => f ((n : ℤ)+1)) := hs.comp_injective hinj
  have hsplit : (∑' i : ℤ, f i) =
      (∑' n : ℕ, f (-(n : ℤ))) + ∑' n : ℕ, f ((n : ℤ)+1) := by
    rw [← tsum_comp_neg f]
    exact tsum_of_nat_of_neg_add_one hneg (by simpa only [neg_neg] using hpos)
  rw [show (∑' i : ℤ, traceKernel hβ i * (u (m+i) : ℝ)) = ∑' i : ℤ, f i from rfl, hsplit]
  unfold periodicTraceFilter periodicBilateral
  have hneg_eq : (∑' n : ℕ, f (-(n : ℤ))) =
      -(∑' n : ℕ, (u (m-(n : ℤ)) : ℝ) * pisotStableSums hβ n (firstCoordinate hβ)) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro n
    simp only [f, traceKernel_nonpos, neg_mul, sub_eq_add_neg]
    ring
  have hpos_eq : (∑' n : ℕ, f ((n : ℤ)+1)) =
      ∑' n : ℕ, (u (m+(n : ℤ)+1) : ℝ) * (β ^ (n+1))⁻¹ := by
    apply tsum_congr
    intro n
    change traceKernel hβ ((n+1 : ℕ) : ℤ) * (u (m+((n : ℤ)+1)) : ℝ) = _
    rw [traceKernel_pos hβ (by omega)]
    rw [add_assoc, mul_comm]
  rw [hneg_eq, hpos_eq]
  simp only [smul_eq_mul]
  ring

/-- `eq:pisot-trace-filter`: the literal finite backward filter
agrees with the general finite-backward scalar convolution.
-/
theorem finiteBackwardTraceFilter_eq_bilateral {β : ℝ} (hβ : IsPisot β)
    (u : ℤ → ℤ) (m : ℕ) :
    finiteBackwardTraceFilter hβ (fun n => u (n : ℤ)) m =
      finiteBackwardBilateral (fun n => (u n : ℝ))
        (fun j => (β ^ (j+1))⁻¹)
        (fun j => pisotStableSums hβ j (firstCoordinate hβ)) m := by
  unfold finiteBackwardTraceFilter bilateralForwardScalar finiteBackwardBilateral
  apply congrArg₂ (fun x y : ℝ => x - y)
  · apply tsum_congr
    intro j
    simp only [Nat.cast_add, Nat.cast_one, smul_eq_mul, div_eq_mul_inv]
  · apply sum_congr rfl
    intro j hj
    dsimp only
    rw [Nat.cast_sub (Nat.le_of_lt (mem_range.mp hj))]
    rfl

/-- `eq:pisot-trace-filter`: completing a bounded past changes
the exact real filter by a quantity tending to zero.
-/
theorem finiteBackwardTraceFilter_completion {β : ℝ} (hβ : IsPisot β)
    (u : ℤ → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n : ℤ, |(u n : ℝ)| ≤ C) :
    Tendsto (fun m : ℕ => finiteBackwardTraceFilter hβ (fun n => u (n : ℤ)) m -
      periodicTraceFilter hβ u (m : ℤ)) atTop (𝓝 0) := by
  have hb : Summable (fun j => ‖pisotStableSums hβ j (firstCoordinate hβ)‖) := by
    apply (pisotStableSums_norm_summable hβ).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    exact norm_le_pi_norm _ _
  simpa only [finiteBackwardTraceFilter_eq_bilateral, periodicTraceFilter] using
    finiteBackwardBilateral_error_tendsto_zero (fun n => (u n : ℝ))
      (fun j => (β ^ (j+1))⁻¹)
      (fun j => pisotStableSums hβ j (firstCoordinate hβ)) hC hu hb

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.periodicTraceFilter_periodic
#print axioms LambertDigits.Divisors.traceKernel_abs_summable
#print axioms LambertDigits.Divisors.periodicTraceFilter_summable
#print axioms LambertDigits.Divisors.periodicTraceFilter_eq_tsum
#print axioms LambertDigits.Divisors.finiteBackwardTraceFilter_eq_bilateral
#print axioms LambertDigits.Divisors.finiteBackwardTraceFilter_completion
