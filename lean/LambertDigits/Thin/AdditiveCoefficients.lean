import LambertDigits.Applications.Classical.ThinSeriesAdapter

/-! # The additive part of the rationality criterion before Corollary

The existing sequence `additiveDivisorCoefficients f` is literally the
paper's prime-power increment sequence. The arbitrary thin perturbation
sequence is added to it. The divisor adapter holds at positive indices;
the values of `f`, `c`, and the resulting sequence at zero remain free.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical

/-- Thin integer sequences are closed under pointwise addition. -/
theorem isThin_add {c d : ℕ → ℤ} (hc : IsThin c) (hd : IsThin d) :
    IsThin (fun a => c a + d a) := by
  change Summable (fun a => |((c a + d a : ℤ) : ℝ)| / a)
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) (hc.add hd)
  simp only [Int.cast_add]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg a)

/-- The increment sequence already constructed is thin under exactly
the growth hypothesis of Corollary and convergence of the active prime sum.
-/
theorem additiveDivisorCoefficients_isThin {f : ℕ → ℤ}
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (LambertDigits.Averages.activePrimeReciprocals f)) :
    IsThin (LambertDigits.Averages.additiveDivisorCoefficients f) := by
  obtain ⟨C, hC⟩ := hgrowth
  have hC2 : |(f 2 : ℝ)| ≤ C := by
    simpa using hC 2 1 Nat.prime_two (by decide)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC2
  exact LambertDigits.Averages.summable_additiveDivisorCoefficients hC0 hC hsum

/-- The canonical sequence `d=c'+c` in the paragraph before Corollary.
-/
def perturbedDivisorCoefficients (f c : ℕ → ℤ) (a : ℕ) : ℤ :=
  LambertDigits.Averages.additiveDivisorCoefficients f a + c a

/-- The canonical total divisor sequence is thin. Additivity is visible
as a common hypothesis of the paragraph, but is unnecessary for this estimate
alone. -/
theorem perturbedDivisorCoefficients_isThin {f c : ℕ → ℤ}
    (_hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (LambertDigits.Averages.activePrimeReciprocals f))
    (hc : IsThin c) : IsThin (perturbedDivisorCoefficients f c) :=
  isThin_add (additiveDivisorCoefficients_isThin hgrowth hsum) hc

/-- The existing divisor adapter after substituting the vanishing
increment coefficient at one. -/
theorem fullDivisorSum_additiveDivisorCoefficients {f : ℕ → ℤ}
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n) {n : ℕ} (hn : 0 < n) :
    LambertDigits.Pisot.Geometry.fullDivisorSum (LambertDigits.Averages.additiveDivisorCoefficients f) n = f n := by
  rw [LambertDigits.Pisot.Geometry.fullDivisorSum_eq_c1_add_lambertDivisorSum _ hn.ne',
    LambertDigits.Averages.additiveDivisorCoefficients_eq_zero_of_lt_two f (by decide : 1 < 2),
    zero_add, LambertDigits.Averages.lambertDivisorSum_additiveDivisorCoefficients hf hn.ne']

/-- The literal positive divisor identity `1*d=f+e`, including `c 1`. -/
theorem fullDivisorSum_perturbedDivisorCoefficients {f c : ℕ → ℤ}
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n) {n : ℕ} (hn : 0 < n) :
    LambertDigits.Pisot.Geometry.fullDivisorSum (perturbedDivisorCoefficients f c) n =
      f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n := by
  calc
    LambertDigits.Pisot.Geometry.fullDivisorSum (perturbedDivisorCoefficients f c) n =
        LambertDigits.Pisot.Geometry.fullDivisorSum (LambertDigits.Averages.additiveDivisorCoefficients f) n +
          LambertDigits.Pisot.Geometry.fullDivisorSum c n := by
      simp only [LambertDigits.Pisot.Geometry.fullDivisorSum, perturbedDivisorCoefficients, sum_add_distrib]
    _ = _ := by rw [fullDivisorSum_additiveDivisorCoefficients hf hn]

/-- The actual positive digit series is exactly the full Lambert
series of the canonical coefficient sequence. -/
theorem betaSeries_thinPerturbation_eq_lambertSeries {B : ℕ} (hB : 2 ≤ B)
    {f c : ℕ → ℤ}
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (LambertDigits.Averages.activePrimeReciprocals f))
    (hc : IsThin c) :
    LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) (fun n => f n + LambertDigits.Pisot.Geometry.fullDivisorSum c n) =
      lambertSeries B (perturbedDivisorCoefficients f c) := by
  have hd := perturbedDivisorCoefficients_isThin hf hgrowth hsum hc
  rw [lambertSeries_eq_betaSeries_fullDivisorSum hB hd,
    LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ, LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
  apply tsum_congr
  intro n
  rw [fullDivisorSum_perturbedDivisorCoefficients hf (Nat.succ_pos n)]

/-- Explicit convergence of the unchanged digit series to the claimed
value; the series identity uses no convention for divergent `tsum`s. -/
theorem hasSum_thinPerturbation_lambertSeries {B : ℕ} (hB : 2 ≤ B)
    {f c : ℕ → ℤ}
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n →
      f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (hsum : Summable (LambertDigits.Averages.activePrimeReciprocals f))
    (hc : IsThin c) :
    HasSum (fun n : ℕ => ((f (n + 1) + LambertDigits.Pisot.Geometry.fullDivisorSum c (n + 1) : ℤ) : ℝ) /
      (B : ℝ) ^ (n + 1)) (lambertSeries B (perturbedDivisorCoefficients f c)) := by
  have hd := perturbedDivisorCoefficients_isThin hf hgrowth hsum hc
  have hβ : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hs := LambertDigits.Pisot.Geometry.hasSum_betaSeries_fullDivisorSum hβ hd
  rw [← lambertSeries_eq_betaSeries_fullDivisorSum hB hd] at hs
  convert hs using 1
  funext n
  rw [fullDivisorSum_perturbedDivisorCoefficients hf (Nat.succ_pos n)]

end LambertDigits.Thin

#print axioms LambertDigits.Thin.additiveDivisorCoefficients_isThin
#print axioms LambertDigits.Thin.perturbedDivisorCoefficients_isThin
#print axioms LambertDigits.Thin.fullDivisorSum_perturbedDivisorCoefficients
#print axioms LambertDigits.Thin.betaSeries_thinPerturbation_eq_lambertSeries
#print axioms LambertDigits.Thin.hasSum_thinPerturbation_lambertSeries
