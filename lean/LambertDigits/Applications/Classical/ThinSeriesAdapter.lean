import LambertDigits.Applications.Classical.ThinShift
import LambertDigits.Applications.Classical.LambertSeriesAdapter
import LambertDigits.Foundations.Canonical.Pisot_Geometry.Endpoints
import Mathlib.Data.Set.SymmDiff

/-! # The actual full series in Corollary

The existing Lambert rearrangement starts at index two. The adapter
explicitly adds the geometric contribution of `c 1` and obtains exactly
the full divisor sum of LambertDigits.Pisot.Geometry. For indicator sequences, addition of
series is justified by absolute convergence, without a thinness
assumption on the prime set.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical symmDiff

namespace LambertDigits.Applications.Classical

/-- The full thin Lambert series is exactly the beta series of all positive divisors. -/
theorem lambertSeries_eq_betaSeries_fullDivisorSum {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) :
    lambertSeries B c =
      LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Pisot.Geometry.fullDivisorSum c) := by
  have hβ : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hconst : HasSum (fun n : ℕ => (c 1 : ℝ) / (B : ℝ) ^ (n + 1))
      ((c 1 : ℝ) / ((B : ℝ) - 1)) := by
    simpa only [one_dvd, if_true, pow_one, mul_one_div] using
      (LambertDigits.Averages.hasSum_positive_multiples (q := 1) hB (by decide)).mul_left
        (c 1 : ℝ)
  have hdiv := LambertDigits.Pisot.Geometry.hasSum_betaSeries_lambertDivisorSum hβ hc
  have hfull : HasSum
      (fun n : ℕ => (LambertDigits.Pisot.Geometry.fullDivisorSum c (n + 1) : ℝ) / (B : ℝ) ^ (n + 1))
      ((c 1 : ℝ) / ((B : ℝ) - 1) +
        LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Averages.lambertDivisorSum c)) := by
    convert hconst.add hdiv using 1
    funext n
    rw [LambertDigits.Pisot.Geometry.fullDivisorSum_eq_c1_add_lambertDivisorSum c
      (by omega : n + 1 ≠ 0), Int.cast_add, add_div]
  calc
    lambertSeries B c = (c 1 : ℝ) / ((B : ℝ) - 1) +
        LambertDigits.Averages.lambert B c := lambertSeries_eq_one_add_lambert hB hc
    _ = (c 1 : ℝ) / ((B : ℝ) - 1) +
        LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Averages.lambertDivisorSum c) := by
      rw [LambertDigits.Averages.lambert_eq_additiveSeries_divisorSum hB
        (LambertDigits.Averages.summable_lambertTerm hB hc).norm,
        LambertDigits.Pisot.Geometry.betaSeries_natCast_eq_additiveSeries]
    _ = LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Pisot.Geometry.fullDivisorSum c) :=
      hfull.unique (LambertDigits.Pisot.Geometry.hasSum_betaSeries_fullDivisorSum hβ hc)

/-- The full indicator series agrees with the existing set-Lambert definition. -/
theorem lambertSeries_set_eq_primeLambert (B : ℕ) (P : Set ℕ) :
    lambertSeries B (setCoefficients P) = LambertDigits.Averages.primeLambert B P := by
  unfold lambertSeries LambertDigits.Averages.primeLambert
  apply tsum_congr
  intro a
  by_cases ha : a ∈ P <;> simp [setCoefficients, Set.indicator, ha]

/-- Prime indicators give the actual beta series of the already constructed `ω_P`. -/
theorem lambertSeries_primeSet_eq_betaSeries {B : ℕ} (hB : 2 ≤ B)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) :
    lambertSeries B (setCoefficients P) =
      LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (LambertDigits.Averages.littleOmegaOn P) := by
  rw [lambertSeries_set_eq_primeLambert,
    LambertDigits.Averages.primeLambert_eq_littleOmegaOnSeries hB P hP,
    LambertDigits.Pisot.Geometry.betaSeries_natCast_eq_additiveSeries]

/-- Absolute convergence licenses subtraction of the literal full Lambert series. -/
theorem lambertSeries_sub_of_summable {B : ℕ} {c d : ℕ → ℤ}
    (hc : Summable (fun a : ℕ => (c a : ℝ) / ((B : ℝ) ^ a - 1)))
    (hd : Summable (fun a : ℕ => (d a : ℝ) / ((B : ℝ) ^ a - 1))) :
    lambertSeries B (fun a => c a - d a) = lambertSeries B c - lambertSeries B d := by
  simp only [lambertSeries, Int.cast_sub, sub_div]
  exact hc.tsum_sub hd

/-- The set comparison keeps every positive term, including a possible term at one. -/
theorem lambertSeries_set_eq_add_difference {B : ℕ} (hB : 2 ≤ B)
    (A P : Set ℕ) :
    lambertSeries B (setCoefficients A) = lambertSeries B (setCoefficients P) +
      lambertSeries B (fun a => setCoefficients A a - setCoefficients P a) := by
  rw [lambertSeries_sub_of_summable
    (summable_set_lambertSeries hB A) (summable_set_lambertSeries hB P)]
  ring

/-- The absolute indicator difference is exactly the symmetric-difference indicator. -/
theorem isThin_setCoefficients_sub_iff (A P : Set ℕ) :
    IsThin (fun a => setCoefficients A a - setCoefficients P a) ↔
      Summable (fun a : ℕ => if a ∈ A ∆ P then (1 : ℝ) / a else 0) := by
  have heq :
      (fun a : ℕ => |((setCoefficients A a - setCoefficients P a : ℤ) : ℝ)| / a) =
        (fun a : ℕ => if a ∈ A ∆ P then (1 : ℝ) / a else 0) := by
    funext a
    by_cases ha : a ∈ A <;> by_cases hp : a ∈ P <;>
      simp [setCoefficients, Set.mem_symmDiff, ha, hp]
  simp only [IsThin, heq]

/-- The active-prime divergence of `ω_P` is the literal reciprocal divergence on P. -/
theorem activePrimeDivergence_littleOmegaOn_iff (P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    LambertDigits.Pisot.Geometry.ActivePrimeDivergence (LambertDigits.Averages.littleOmegaOn P) ↔
      ReciprocalDivergence P := by
  rw [LambertDigits.Pisot.Geometry.active_prime_divergence_iff_preparation,
    LambertDigits.Averages.HasDivergentActivePrimes,
    LambertDigits.Averages.activePrimeReciprocals_littleOmegaOn P hP]
  have heq : P.indicator (fun p : ℕ => (1 : ℝ) / p) =
      (fun p : ℕ => if p ∈ P then (1 : ℝ) / p else 0) := by
    funext p
    by_cases hp : p ∈ P <;> simp [Set.indicator, hp]
  rw [heq]
  rfl

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.lambertSeries_eq_betaSeries_fullDivisorSum
#print axioms LambertDigits.Applications.Classical.lambertSeries_primeSet_eq_betaSeries
#print axioms LambertDigits.Applications.Classical.lambertSeries_set_eq_add_difference
#print axioms LambertDigits.Applications.Classical.isThin_setCoefficients_sub_iff
#print axioms LambertDigits.Applications.Classical.activePrimeDivergence_littleOmegaOn_iff
