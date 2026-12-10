import LambertDigits.Applications.Extensions.D4FourierLog
import LambertDigits.Applications.Extensions.DyadicAlternatingCosine
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Finite alternating averages of the actual d4 Fourier logarithm

. The finite frequency sum is moved through the
genuinely summable uncurry family supplied by D4FourierLog. The
first-moment contract is not needed for this finite interchange.
It is consumed separately by D4AlternatingTail.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the literal finite
alternating average of the complete original Fourier logarithms. -/
def d4AlternatingLogMean (ψ R : ℕ) : ℝ :=
  (∑ k ∈ range (2 ^ R), (-1 : ℝ)^k * Real.log ‖d4Fourier ψ k‖) /
    (2 : ℝ)^R

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the averaged
original-mark column. The source phase remains ψ+j+1 modulo two. -/
def d4AveragedFourierTerm (ψ R j u : ℕ) : ℝ :=
  d4MarkDensity u ((ψ + j + 1) % 2) *
    dyadicAlternatingCosine R (j + 1) u

/-- Paper: prop:carry-phase-d4 (Proposition D.2), cancellation of
the constant Fourier term in each positive dyadic averaging block. -/
theorem alternatingRealSignSumZero (R : ℕ) (hR : 1 ≤ R) :
    (∑ k ∈ range (2 ^ R), (-1 : ℝ)^k) = 0 := by
  have h := dyadicAlternatingCosineAbsLe R 1 0 hR
  have hz : dyadicAlternatingCosine R 1 0 = 0 := by
    apply abs_eq_zero.mp
    exact le_antisymm (by simpa using h) (abs_nonneg _)
  have hden : (2 : ℝ)^R ≠ 0 := by positivity
  simpa only [dyadicAlternatingCosine, Nat.cast_zero, mul_zero,
    zero_div, Real.cos_zero, mul_one, div_eq_zero_iff, hden, or_false] using hz

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the finite
frequency average of each genuine logarithmic summand is exactly its
original density times the proved alternating cosine kernel. -/
theorem d4CosineTermFiniteMean (ψ R : ℕ) (hR : 1 ≤ R) (j u : ℕ) :
    (∑ k ∈ range (2 ^ R), (-1 : ℝ)^k * d4CosineTerm ψ k j u) /
      (2 : ℝ)^R = d4AveragedFourierTerm ψ R j u := by
  have he :
      (∑ k ∈ range (2 ^ R), (-1 : ℝ)^k * d4CosineTerm ψ k j u) =
        d4MarkDensity u ((ψ + j + 1) % 2) *
          ((∑ k ∈ range (2 ^ R), (-1 : ℝ)^k *
              Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ)^(j + 1))) -
            ∑ k ∈ range (2 ^ R), (-1 : ℝ)^k) := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    simp only [d4CosineTerm, Int.cast_natCast]
    ring
  rw [he, alternatingRealSignSumZero R hR, sub_zero]
  unfold d4AveragedFourierTerm dyadicAlternatingCosine
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the averaged
joint (j,u) family remains genuinely summable after the finite k-average. -/
theorem d4AveragedFourierTermSummable (ψ R : ℕ) (hR : 1 ≤ R) :
    Summable (Function.uncurry (d4AveragedFourierTerm ψ R)) := by
  have hs : ∀ k ∈ range (2 ^ R),
      Summable (fun ju : ℕ × ℕ => (-1 : ℝ)^k *
        d4CosineTerm ψ k ju.1 ju.2) := by
    intro k hk
    exact (d4CosineTermSummable ψ k).mul_left ((-1 : ℝ)^k)
  have hf := (summable_sum hs).div_const ((2 : ℝ)^R)
  exact hf.congr (fun ju => d4CosineTermFiniteMean ψ R hR ju.1 ju.2)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), finite Fourier
averaging commutes with the actual convergent joint logarithmic series. -/
theorem d4AlternatingLogMeanEqJoint (ψ R : ℕ) (hR : 1 ≤ R) :
    d4AlternatingLogMean ψ R =
      2 * ∑' ju : ℕ × ℕ, d4AveragedFourierTerm ψ R ju.1 ju.2 := by
  have hs : ∀ k ∈ range (2 ^ R),
      Summable (fun ju : ℕ × ℕ => (-1 : ℝ)^k *
        d4CosineTerm ψ k ju.1 ju.2) := by
    intro k hk
    exact (d4CosineTermSummable ψ k).mul_left ((-1 : ℝ)^k)
  have hlog (k : ℕ) : Real.log ‖d4Fourier ψ k‖ =
      2 * ∑' ju : ℕ × ℕ, d4CosineTerm ψ k ju.1 ju.2 := by
    calc
      _ = 2 * ∑' j : ℕ, ∑' u : ℕ, d4CosineTerm ψ k j u :=
        d4FourierLogFormulaOfPure ψ k
      _ = _ := congrArg (fun x : ℝ => 2 * x)
        (d4CosineTermSummable ψ k).tsum_prod.symm
  have hfinite :
      (∑ k ∈ range (2 ^ R), (-1 : ℝ)^k * Real.log ‖d4Fourier ψ k‖) =
        2 * ∑ k ∈ range (2 ^ R), ∑' ju : ℕ × ℕ,
          (-1 : ℝ)^k * d4CosineTerm ψ k ju.1 ju.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [hlog, tsum_mul_left]
    ring
  unfold d4AlternatingLogMean
  rw [hfinite, ← Summable.tsum_finsetSum hs]
  calc
    (2 * ∑' ju : ℕ × ℕ,
        ∑ k ∈ range (2 ^ R), (-1 : ℝ)^k * d4CosineTerm ψ k ju.1 ju.2) /
          (2 : ℝ)^R =
        2 * ∑' ju : ℕ × ℕ,
          (∑ k ∈ range (2 ^ R), (-1 : ℝ)^k *
            d4CosineTerm ψ k ju.1 ju.2) / (2 : ℝ)^R := by
      rw [tsum_div_const]
      ring
    _ = _ := by
      congr 1
      exact tsum_congr (fun ju => d4CosineTermFiniteMean ψ R hR ju.1 ju.2)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the iterated
form of the finite alternating Fourier average, justified by the
genuinely summable joint averaged family. -/
theorem d4AlternatingLogMeanEqColumns (ψ R : ℕ) (hR : 1 ≤ R) :
    d4AlternatingLogMean ψ R =
      2 * ∑' j : ℕ, ∑' u : ℕ, d4AveragedFourierTerm ψ R j u := by
  rw [d4AlternatingLogMeanEqJoint ψ R hR]
  exact congrArg (fun x : ℝ => 2 * x)
    (by simpa only [Function.uncurry_def] using
      (d4AveragedFourierTermSummable ψ R hR).tsum_prod)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the first
averaged column is the actual source-phase mass, including the zero
contribution of every even or zero original mark. -/
theorem d4AveragedFourierFirstColumn (ψ R : ℕ) :
    (∑' u : ℕ, d4AveragedFourierTerm ψ R 0 u) =
      ∑' u : ℕ, d4MarkDensity u ((ψ + 1) % 2) := by
  apply tsum_congr
  intro u
  by_cases hu : Odd u
  · simp only [d4AveragedFourierTerm, Nat.add_zero, zero_add,
      dyadicAlternatingCosineFirst R u hu, mul_one]
  · simp only [d4AveragedFourierTerm, Nat.add_zero, zero_add,
      d4MarkDensityZeroOfNotOdd u _ hu, zero_mul]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), all later
columns before the dyadic tail vanish for the actual original law. -/
theorem d4AveragedFourierMiddleColumn (ψ R j : ℕ)
    (hj : 1 ≤ j) (hjR : j < R) :
    (∑' u : ℕ, d4AveragedFourierTerm ψ R j u) = 0 := by
  have he : ∀ u : ℕ, d4AveragedFourierTerm ψ R j u = 0 := by
    intro u
    by_cases hu : Odd u
    · rw [d4AveragedFourierTerm,
        dyadicAlternatingCosineMiddle R (j + 1) u (by omega) (by omega) hu,
        mul_zero]
    · rw [d4AveragedFourierTerm, d4MarkDensityZeroOfNotOdd u _ hu, zero_mul]
  simp only [he, tsum_zero]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the complete
finite block of columns below R equals precisely the first phase mass. -/
theorem d4AveragedFourierInitialColumns (ψ R : ℕ) (hR : 1 ≤ R) :
    (∑ j ∈ range R, ∑' u : ℕ, d4AveragedFourierTerm ψ R j u) =
      ∑' u : ℕ, d4MarkDensity u ((ψ + 1) % 2) := by
  calc
    _ = ∑' u : ℕ, d4AveragedFourierTerm ψ R 0 u := by
      apply sum_eq_single 0
      · intro j hj hj0
        exact d4AveragedFourierMiddleColumn ψ R j (by omega) (mem_range.mp hj)
      · intro h
        exact (h (mem_range.mpr (by omega))).elim
    _ = _ := d4AveragedFourierFirstColumn ψ R

end LambertDigits.Applications.Extensions
