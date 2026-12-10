import LambertDigits.Applications.Extensions.D4AveragedFourier
import LambertDigits.Applications.Extensions.D4PhaseMoment
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The quantitative tail for the full original d4 Fourier law

. The only named input is the unchanged genuine
summable full first-moment contract. No truncated or freely chosen
mark law is substituted. The final head has exactly the inherited
D4AlternatingFourierTail type and keeps its constant 2*pi*M/2^R.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the dyadic
weight in the tail begins at the original column R+1. -/
def d4DyadicTailWeight (R n : ℕ) : ℝ :=
  Real.pi / (2 : ℝ)^(n + R + 1)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact
geometric factorization of the original tail weight. -/
theorem d4DyadicTailWeightEq (R n : ℕ) :
    d4DyadicTailWeight R n = (Real.pi / (2 : ℝ)^R) / 2 / (2 : ℝ)^n := by
  unfold d4DyadicTailWeight
  rw [pow_add, pow_add, pow_one]
  field_simp <;> ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the complete
geometric tail weight sums to pi/2^R with no rounding of R. -/
theorem d4DyadicTailWeightHasSum (R : ℕ) :
    HasSum (d4DyadicTailWeight R) (Real.pi / (2 : ℝ)^R) :=
  (hasSum_geometric_two' (Real.pi / (2 : ℝ)^R)).congr_fun
    (fun n => d4DyadicTailWeightEq R n)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), a product
majorant using the actual full original two-phase mark moment. -/
def d4TailMajorant (R : ℕ) (nu : ℕ × ℕ) : ℝ :=
  d4DyadicTailWeight R nu.1 *
    ((nu.2 : ℝ) * (d4MarkDensity nu.2 0 + d4MarkDensity nu.2 1))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), summability
of the genuine joint majorant, obtained by multiplying two nonnegative
summable families rather than by a totalized iterated sum. -/
theorem d4TailMajorantSummable
    (hMoment : D4FullMarkMomentBound d4MarkDensity) (R : ℕ) :
    Summable (d4TailMajorant R) := by
  apply (d4DyadicTailWeightHasSum R).summable.mul_of_nonneg hMoment.1
  · intro n
    unfold d4DyadicTailWeight
    positivity
  · intro u
    exact mul_nonneg (Nat.cast_nonneg u)
      (add_nonneg (d4MarkDensityNonnegative u 0) (d4MarkDensityNonnegative u 1))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact
sum of the full joint majorant is pi times the original first moment
divided by 2^R. -/
theorem d4TailMajorantHasSum
    (hMoment : D4FullMarkMomentBound d4MarkDensity) (R : ℕ) :
    HasSum (d4TailMajorant R) (Real.pi * d4MarkMoment / (2 : ℝ)^R) := by
  have hs := d4TailMajorantSummable hMoment R
  have ht : (∑' nu : ℕ × ℕ, d4TailMajorant R nu) =
      Real.pi * d4MarkMoment / (2 : ℝ)^R := by
    rw [hs.tsum_prod]
    simp only [d4TailMajorant, tsum_mul_left]
    rw [tsum_mul_right, (d4DyadicTailWeightHasSum R).tsum_eq]
    change (Real.pi / (2 : ℝ)^R) * d4MarkMoment =
      Real.pi * d4MarkMoment / (2 : ℝ)^R
    ring
  simpa only [ht] using hs.hasSum

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the literal
original-mark column is controlled by the original full moment density.
Its source phase is still ψ+(n+R)+1 modulo two. -/
theorem d4AveragedFourierTailTermBound (ψ R : ℕ) (hR : 1 ≤ R) (n u : ℕ) :
    ‖d4AveragedFourierTerm ψ R (n + R) u‖ ≤ d4TailMajorant R (n, u) := by
  rw [Real.norm_eq_abs, d4AveragedFourierTerm, abs_mul,
    abs_of_nonneg (d4MarkDensityNonnegative _ _)]
  calc
    d4MarkDensity u ((ψ + (n + R) + 1) % 2) *
        |dyadicAlternatingCosine R (n + R + 1) u| ≤
      d4MarkDensity u ((ψ + (n + R) + 1) % 2) *
        (Real.pi * (u : ℝ) / (2 : ℝ)^(n + R + 1)) :=
      mul_le_mul_of_nonneg_left
        (dyadicAlternatingCosineAbsLe R (n + R + 1) u hR)
        (d4MarkDensityNonnegative _ _)
    _ = d4DyadicTailWeight R n *
        ((u : ℝ) * d4MarkDensity u ((ψ + (n + R) + 1) % 2)) := by
      unfold d4DyadicTailWeight
      ring
    _ ≤ d4DyadicTailWeight R n *
        ((u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1)) :=
      mul_le_mul_of_nonneg_left
        (d4PhaseWeightedDensityBounds u (ψ + (n + R) + 1)).2
        (by unfold d4DyadicTailWeight; positivity)
    _ = _ := rfl

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the full
joint tail family is genuinely summable under the unchanged first-moment
contract; hence the later tail norm cannot hide divergence. -/
theorem d4AveragedFourierTailSummable
    (hMoment : D4FullMarkMomentBound d4MarkDensity)
    (ψ R : ℕ) (hR : 1 ≤ R) :
    Summable (fun nu : ℕ × ℕ => d4AveragedFourierTerm ψ R (nu.1 + R) nu.2) :=
  (d4TailMajorantSummable hMoment R).of_norm_bounded
    (fun nu => d4AveragedFourierTailTermBound ψ R hR nu.1 nu.2)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual
iterated original tail has the literal bound pi*M/2^R before the factor
two from the logarithmic Fourier formula. -/
theorem d4AveragedFourierTailAbsLe
    (hMoment : D4FullMarkMomentBound d4MarkDensity)
    (ψ R : ℕ) (hR : 1 ≤ R) :
    |∑' n : ℕ, ∑' u : ℕ, d4AveragedFourierTerm ψ R (n + R) u| ≤
      Real.pi * d4MarkMoment / (2 : ℝ)^R := by
  have hs := d4AveragedFourierTailSummable hMoment ψ R hR
  have hb := tsum_of_norm_bounded
    (f := fun nu : ℕ × ℕ => d4AveragedFourierTerm ψ R (nu.1 + R) nu.2)
    (d4TailMajorantHasSum hMoment R)
    (fun nu : ℕ × ℕ => d4AveragedFourierTailTermBound ψ R hR nu.1 nu.2)
  rw [hs.tsum_prod, Real.norm_eq_abs] at hb
  exact hb

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact
remainder after all finite columns have been evaluated. The index zero
of this tail is the original column R+1. -/
theorem d4AlternatingLogMeanRemainder (ψ R : ℕ) (hR : 1 ≤ R) :
    d4AlternatingLogMean ψ R -
        2 * ∑' u : ℕ, d4MarkDensity u ((ψ + 1) % 2) =
      2 * ∑' n : ℕ, ∑' u : ℕ, d4AveragedFourierTerm ψ R (n + R) u := by
  have hs : Summable (fun j : ℕ => ∑' u : ℕ, d4AveragedFourierTerm ψ R j u) :=
    (d4AveragedFourierTermSummable ψ R hR).prod
  have he := Summable.sum_add_tsum_nat_add R hs
  rw [d4AlternatingLogMeanEqColumns ψ R hR, ← he,
    d4AveragedFourierInitialColumns ψ R hR]
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact
inherited alternating Fourier tail contract for the complete actual d4
law, under only the separately discharged full original mark moment. -/
theorem d4AlternatingFourierTailOfMoment
    (hMoment : D4FullMarkMomentBound d4MarkDensity) :
    D4AlternatingFourierTail d4Fourier d4MarkDensity := by
  intro ψ R hR
  change |d4AlternatingLogMean ψ R -
      2 * ∑' u : ℕ, d4MarkDensity u ((ψ + 1) % 2)| ≤
    2 * Real.pi * d4MarkMoment / (2 : ℝ)^R
  rw [d4AlternatingLogMeanRemainder ψ R hR, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |∑' n : ℕ, ∑' u : ℕ, d4AveragedFourierTerm ψ R (n + R) u| ≤
        2 * (Real.pi * d4MarkMoment / (2 : ℝ)^R) :=
      mul_le_mul_of_nonneg_left (d4AveragedFourierTailAbsLe hMoment ψ R hR) (by norm_num)
    _ = _ := by ring

end LambertDigits.Applications.Extensions
