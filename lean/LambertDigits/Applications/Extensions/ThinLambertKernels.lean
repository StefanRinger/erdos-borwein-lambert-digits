import LambertDigits.Pisot.Twist.PeriodicApproximation
import LambertDigits.Pisot.Twist.LambertBasis

/-! Thin changes with periodic weights of the quotient
n/a. This retains arbitrary even composite indices; a periodic multiplier
of n alone would not represent these corrections. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Twist LambertDigits.Averages
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: cor:prime-index (Corollary 9.18), a genuine quotient weight,
extended to all integers and supported precisely on multiples of a.
-/
def quotientWeight (g : ℤ → ℤ) (a : ℕ) (z : ℤ) : ℤ :=
  if (a : ℤ) ∣ z then g (z / (a : ℤ)) else 0

/-- Paper: cor:prime-index (Corollary 9.18), each fixed divisor kernel
has its exact integer period, including negative read positions.
-/
theorem quotientWeightPeriodic {g : ℤ → ℤ} {a k : ℕ} (ha : 0 < a)
    (hg : Function.Periodic g (k : ℤ)) :
    Function.Periodic (quotientWeight g a) ((k * a : ℕ) : ℤ) := by
  intro z
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have had : (a : ℤ) ∣ ((k * a : ℕ) : ℤ) := by
    exact_mod_cast (dvd_mul_left a k)
  simp only [quotientWeight, dvd_add_left had]
  split_ifs
  · rw [Nat.cast_mul, Int.add_mul_ediv_right _ _ ha0]
    exact hg _
  · rfl

/-- Paper: cor:prime-index (Corollary 9.18), the finite original-index
cutoff uses one common integer period.
-/
def periodicLambertCutoff (c : ℕ → ℤ) (g : ℤ → ℤ) (Q : ℕ) (z : ℤ) : ℤ :=
  ∑ a ∈ Icc 1 Q, c a * quotientWeight g a z

/-- Paper: cor:prime-index (Corollary 9.18), finite cutoff periodicity
does not impose a parity or primality restriction on the retained indices.
-/
theorem periodicLambertCutoffPeriodic (c : ℕ → ℤ) {g : ℤ → ℤ} {k : ℕ}
    (hg : Function.Periodic g (k : ℤ)) (Q : ℕ) :
    Function.Periodic (periodicLambertCutoff c g Q) ((k * Q.factorial : ℕ) : ℤ) := by
  intro z
  unfold periodicLambertCutoff
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := by have := (mem_Icc.mp ha).1; omega
  obtain ⟨j, hj⟩ := Nat.dvd_factorial ha0 (mem_Icc.mp ha).2
  have hp := (quotientWeightPeriodic ha0 hg).nat_mul j
  have he : (j : ℤ) * ((k * a : ℕ) : ℤ) = ((k * Q.factorial : ℕ) : ℤ) := by
    rw [hj]
    push_cast
    ring
  rw [he] at hp
  rw [hp z]

/-- Paper: cor:prime-index (Corollary 9.18), the periodic extension is
exactly the truncated divisor convolution on positive natural arguments.
-/
theorem periodicLambertCutoffNat (c : ℕ → ℤ) (g : ℤ → ℤ) (Q n : ℕ) :
    periodicLambertCutoff c g Q (n : ℤ) =
      periodicDivisorCutoff (fun a => c a * g ((n / a : ℕ) : ℤ)) Q (n : ℤ) := by
  simp only [periodicLambertCutoff, periodicDivisorCutoff, quotientWeight,
    mul_ite, mul_zero, Int.natCast_dvd_natCast, ← Int.natCast_ediv]

/-- Paper: cor:prime-index (Corollary 9.18), an exact signed tail
identity before any absolute-value estimate is applied.
-/
theorem lambertConvolutionSubCutoff (c : ℕ → ℤ) (g : ℤ → ℤ) {Q n : ℕ}
    (hQ : 1 ≤ Q) (hn : n ≠ 0) :
    lambertConvolution c (fun j => g (j : ℤ)) n - periodicLambertCutoff c g Q n =
      lambertDivisorSum (fun a => divisorCoeffTail c Q a * g ((n / a : ℕ) : ℤ)) n := by
  rw [periodicLambertCutoffNat]
  change fullDivisorSum (fun a => c a * g ((n / a : ℕ) : ℤ)) n -
    periodicDivisorCutoff (fun a => c a * g ((n / a : ℕ) : ℤ)) Q n = _
  rw [fullDivisorSum_sub_periodicDivisorCutoff _ hQ hn]
  apply congrArg (fun v : ℕ → ℤ => lambertDivisorSum v n)
  funext a
  by_cases ha : Q < a <;> simp [divisorCoeffTail, ha]

/-- Paper: cor:prime-index (Corollary 9.18), the exact prefix error is
bounded by the reciprocal thin tail, with constant one.
-/
theorem sumAbsConvolutionCutoffErrorLe (c : ℕ → ℤ) (g : ℤ → ℤ)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (hg : ∀ z : ℤ, |(g z : ℝ)| ≤ 1) {Q : ℕ} (hQ : 1 ≤ Q) (X : ℕ) :
    ∑ n ∈ Icc 1 X,
      |((lambertConvolution c (fun j => g (j : ℤ)) n -
        periodicLambertCutoff c g Q n : ℤ) : ℝ)| ≤
      (X : ℝ) * reciprocalCoeffMass (divisorCoeffTail c Q) := by
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 X) :
      |((lambertConvolution c (fun j => g (j : ℤ)) n -
        periodicLambertCutoff c g Q n : ℤ) : ℝ)| ≤
      ∑ a ∈ Icc 2 X, if a ∣ n then |(divisorCoeffTail c Q a : ℝ)| else 0 := by
    rw [lambertConvolutionSubCutoff c g hQ (by have := (mem_Icc.mp hn).1; omega)]
    apply (abs_lambertDivisorSum_le_prefix
      (fun a => divisorCoeffTail c Q a * g ((n / a : ℕ) : ℤ))
      (mem_Icc.mp hn).1 (mem_Icc.mp hn).2).trans
    apply sum_le_sum
    intro a _
    by_cases ha : a ∣ n
    · simp only [if_pos ha, Int.cast_mul, abs_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hg ((n / a : ℕ) : ℤ))
          (abs_nonneg (divisorCoeffTail c Q a : ℝ))
    · simp only [if_neg ha, le_refl]
  have ht := summable_divisorCoeffTail hc Q
  calc
    _ ≤ ∑ n ∈ Icc 1 X, ∑ a ∈ Icc 2 X,
        if a ∣ n then |(divisorCoeffTail c Q a : ℝ)| else 0 := sum_le_sum hpoint
    _ = ∑ a ∈ Icc 2 X, ((X / a : ℕ) : ℝ) * |(divisorCoeffTail c Q a : ℝ)| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_prefix_multiples]
    _ ≤ ∑ a ∈ Icc 2 X, (X : ℝ) * (|(divisorCoeffTail c Q a : ℝ)| / a) := by
      apply sum_le_sum
      intro a _
      calc
        _ ≤ ((X : ℝ) / a) * |(divisorCoeffTail c Q a : ℝ)| :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (abs_nonneg _)
        _ = _ := by ring
    _ = (X : ℝ) * ∑ a ∈ Icc 2 X, |(divisorCoeffTail c Q a : ℝ)| / a :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ht.sum_le_tsum _ (fun _ _ => by positivity)) (Nat.cast_nonneg X)

/-- Paper: cor:prime-index (Corollary 9.18), the coefficient form of
the thin-index perturbation has a genuine mean-periodic Pisot orbit.
-/
theorem thinLambertConvolutionMeanPeriodic {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (g : ℤ → ℤ)
    (hcBound : ∀ a : ℕ, |(c a : ℝ)| ≤ 1)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (hgBound : ∀ z : ℤ, |(g z : ℝ)| ≤ 1)
    (k : ℕ) (hk : 0 < k) (hg : Function.Periodic g (k : ℤ)) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (betaSeries β (lambertConvolution c (fun j => g (j : ℤ)))) (pisotDegree β)) := by
  have hu : Summable (fun n : ℕ =>
      (lambertConvolution c (fun j => g (j : ℤ)) (n + 1) : ℝ) / β ^ (n + 1)) := by
    apply (hasSum_betaSeries_of_linear_bound hβ.1 (C := 1) ?_).summable
    intro n _
    simpa only [one_mul] using
      lambertConvolution_abs_le c (fun j => g (j : ℤ)) hcBound (fun j => hgBound j) n
  apply meanPeriodicApproximation_of_periodic_prefix_approximation hβ _ hu
  intro δ hδ
  obtain ⟨Q, hQ, htail⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_reciprocalCoeffMass_tail hc).eventually_lt_const hδ)).exists
  refine ⟨k * Q.factorial, Nat.mul_pos hk (Nat.factorial_pos Q),
    periodicLambertCutoff c g Q, periodicLambertCutoffPeriodic c hg Q, ?_⟩
  intro X
  exact (sumAbsConvolutionCutoffErrorLe c g hc hgBound hQ X).trans
    (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right htail.le (Nat.cast_nonneg X))

/-- Paper: cor:prime-index (Corollary 9.18), the literal geometric
rows indexed by arbitrary positive original indices.
-/
def periodicKernelSeries (β : ℝ) (c : ℕ → ℤ) (g : ℤ → ℤ) : ℝ :=
  ∑' a : ℕ+, (c (a : ℕ) : ℝ) *
    ∑' j : ℕ+, (g (j : ℤ) : ℝ) * (β⁻¹) ^ ((a : ℕ) * (j : ℕ))

/-- Paper: cor:prime-index (Corollary 9.18), the existing absolutely
convergent divisor-antidiagonal identity for the actual kernel rows.
-/
theorem periodicKernelSeriesEqBeta {β : ℝ} (hβ : 1 < β)
    (c : ℕ → ℤ) (g : ℤ → ℤ)
    (hc : ∀ a : ℕ, |(c a : ℝ)| ≤ 1) (hg : ∀ z : ℤ, |(g z : ℝ)| ≤ 1) :
    periodicKernelSeries β c g =
      betaSeries β (lambertConvolution c (fun j => g (j : ℤ))) := by
  simpa only [periodicKernelSeries, betaSeries] using
    (tsum_lambertConvolution_eq_rows hβ c (fun j => g (j : ℤ)) hc (fun j => hg j)).symm

/-- Paper: cor:prime-index (Corollary 9.18), thin perturbation in the
original geometric-row form, with no restriction to odd or prime indices.
-/
theorem thinPeriodicKernelSeriesMeanPeriodic {β : ℝ} (hβ : IsPisot β)
    (c : ℕ → ℤ) (g : ℤ → ℤ)
    (hcBound : ∀ a : ℕ, |(c a : ℝ)| ≤ 1)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a))
    (hgBound : ∀ z : ℤ, |(g z : ℝ)| ≤ 1)
    (k : ℕ) (hk : 0 < k) (hg : Function.Periodic g (k : ℤ)) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (periodicKernelSeries β c g) (pisotDegree β)) := by
  rw [periodicKernelSeriesEqBeta hβ.1 c g hcBound hgBound]
  exact thinLambertConvolutionMeanPeriodic hβ c g hcBound hc hgBound k hk hg

end LambertDigits.Applications.Extensions
