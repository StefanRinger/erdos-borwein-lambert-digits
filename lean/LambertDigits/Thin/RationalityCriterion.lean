import LambertDigits.Thin.AdditiveCoefficients
import LambertDigits.Thin.FiniteSupport
import LambertDigits.Thin.DivisorUniqueness

/-! # The paragraph before Corollary: the full rationality criterion

The hypotheses on f are the same as in `LambertDigits.Applications.Classical.cor_9_6_integer`.
The active prime reciprocal series is summable here. The sequence d may
be any integer sequence with the positive divisor representation;
its thinness is proved, not required as an additional hypothesis.
The values f 0, c 0, and d 0 remain free.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- Every positive divisor representation of the additive function
with a thin perturbation automatically has thin coefficients. -/
theorem isThin_of_additive_thin_divisor_representation
    (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (activePrimeReciprocals f))
    (c : ℕ → ℤ) (hc : IsThin c) (d : ℕ → ℤ)
    (hd : ∀ n : ℕ, 0 < n →
      f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum d n) :
    IsThin d := by
  have hcanonical := perturbedDivisorCoefficients_isThin hf hgrowth hsum hc
  apply (fullDivisorSum_isThin_iff (c := perturbedDivisorCoefficients f c)
    (d := d) ?_).mp hcanonical
  intro n hn
  exact (fullDivisorSum_perturbedDivisorCoefficients hf hn).trans (hd n hn)

/-- The paragraph before Corollary for arbitrary d with f+e=1*d
at all positive indices. Neither a sign condition nor IsThin d is used
as an additional hypothesis.
-/
theorem rational_thin_perturbation_iff_finite_support
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (activePrimeReciprocals f))
    (c : ℕ → ℤ) (hc : IsThin c) (d : ℕ → ℤ)
    (hd : ∀ n : ℕ, 0 < n →
      f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum d n) :
    (∃ r : ℚ, (r : ℝ) =
      LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n)) ↔
      Set.Finite {a : ℕ | d a ≠ 0} := by
  rw [betaSeries_thinPerturbation_eq_lambertSeries hB hf hgrowth hsum hc]
  apply (rational_lambertSeries_iff_finite_support hB
    (perturbedDivisorCoefficients_isThin hf hgrowth hsum hc)).trans
  apply fullDivisorSum_finite_support_iff
  intro n hn
  exact (fullDivisorSum_perturbedDivisorCoefficients hf hn).trans (hd n hn)

/-- The directly applicable canonical version d=c′+c from the paper. -/
theorem rational_thin_perturbation_iff_finite_canonical_support
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (activePrimeReciprocals f))
    (c : ℕ → ℤ) (hc : IsThin c) :
    (∃ r : ℚ, (r : ℝ) =
      LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n)) ↔
      Set.Finite {a : ℕ | perturbedDivisorCoefficients f c a ≠ 0} :=
  rational_thin_perturbation_iff_finite_support hB f hf hgrowth hsum c hc
    (perturbedDivisorCoefficients f c)
    (fun _ hn => (fullDivisorSum_perturbedDivisorCoefficients hf hn).symm)

/-- The equivalent irrationality version of the full criterion. -/
theorem irrational_thin_perturbation_iff_infinite_support
    {B : ℕ} (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (activePrimeReciprocals f))
    (c : ℕ → ℤ) (hc : IsThin c) (d : ℕ → ℤ)
    (hd : ∀ n : ℕ, 0 < n →
      f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n = LambertDigits.Pisot.Geometry.fullDivisorSum d n) :
    Irrational (LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n)) ↔
      Set.Infinite {a : ℕ | d a ≠ 0} := by
  exact not_congr (rational_thin_perturbation_iff_finite_support hB f hf hgrowth hsum c hc d hd)

#print axioms isThin_of_additive_thin_divisor_representation
#print axioms rational_thin_perturbation_iff_finite_support
#print axioms rational_thin_perturbation_iff_finite_canonical_support
#print axioms irrational_thin_perturbation_iff_infinite_support

end LambertDigits.Thin
