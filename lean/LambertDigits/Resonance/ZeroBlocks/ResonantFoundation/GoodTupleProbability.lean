import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.GoodTupleMoments

/-!
# Positive good-tuple mass from the raw arithmetic sieve

The two displayed bounds are explicit expressions in core intensities,
collision masses, pattern counts and the per-pattern sieve errors.  Their
positivity is a numerical condition, not an assumed probabilistic moment.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData

noncomputable def rawGoodFirstBound (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (L R : ℕ) (q ε₀ R₀ ε₁ R₁ : ℝ) : ℝ :=
  (1 - ε₀) * (elementarySum D.shifts D.intensity M - D.collisionWeight M) -
    (D.patternCount M : ℝ) * R₀ -
    (markedCoefficient Q L ε₀ ε₁ * elementarySum D.shifts D.intensity M +
      (D.patternCount M : ℝ) * markedRemainder Q L R₀ R₁) / (q * R)

noncomputable def rawGoodSecondBound (D : ArithmeticSieveData) (M : ℕ)
    (ε remainder : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (M + 1), (M.choose t : ℝ) * ((M + t).choose t : ℝ) *
    ((1 + ε (M + t)) * (D.totalIntensity ^ (M + t) / ((M + t).factorial : ℝ)) +
      (D.patternCount (M + t) : ℝ) * remainder (M + t))

theorem goodTuple_mass_from_raw (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (F : ℕ → ℕ → ℕ) (L R : ℕ) (q : ℝ)
    (ε remainder : ℕ → ℝ) (ε₁ R₁ : ℝ)
    (hM : 0 < M) (hR : 0 < R) (hq : 0 < q) (hε₁ : 0 ≤ ε₁)
    (hε : ∀ t ∈ range (M + 1), 0 ≤ ε (M + t))
    (hraw : ∀ t ∈ range (M + 1),
      D.RawExactPatternEstimate (M + t) (ε (M + t)) (remainder (M + t)))
    (hextra : D.RawExtraPrimePatternUpper M Q ε₁ R₁)
    (hF : ∀ n ∈ D.sample, ∀ i ∈ D.shifts,
      F n i ≤ L + primeCountIn Q (n + i))
    (hfirst : 0 < D.rawGoodFirstBound M Q L R q (ε M) (remainder M) ε₁ R₁)
    (hsecond : 0 < D.rawGoodSecondBound M ε remainder) :
    (D.rawGoodFirstBound M Q L R q (ε M) (remainder M) ε₁ R₁) ^ 2 /
        D.rawGoodSecondBound M ε remainder ≤
      ∑ n ∈ D.sample.filter (fun n => D.goodTupleNumber M F R q n ≠ 0), D.weight n := by
  have hz : 0 ∈ range (M + 1) := by simp
  have heM : 0 ≤ ε M := by simpa only [Nat.add_zero] using hε 0 hz
  have hrM : D.RawExactPatternEstimate M (ε M) (remainder M) := by
    simpa only [Nat.add_zero] using hraw 0 hz
  have hf := D.goodTuple_first_moment_from_raw M Q F L R q (ε M) (remainder M) ε₁ R₁
    hM hR hq heM hε₁ hrM hextra hF
  have hs := (D.goodTuple_second_moment_le_binomial M F R q).trans
    (D.binomial_second_moment_upper M ε remainder hε hraw)
  have h := finite_second_moment_lower D.sample D.weight
    (fun n => (D.goodTupleNumber M F R q n : ℝ)) D.weight_nonneg hfirst hsecond hf hs
  simpa only [Nat.cast_ne_zero] using h

theorem regular_goodTuple_mass_from_raw (D : ArithmeticSieveData) (M : ℕ)
    (Q : Finset ℕ) (F : ℕ → ℕ → ℕ) (L R : ℕ) (q : ℝ)
    (ε remainder : ℕ → ℝ) (ε₁ R₁ : ℝ) (regular : ℕ → Prop)
    (hM : 0 < M) (hR : 0 < R) (hq : 0 < q) (hε₁ : 0 ≤ ε₁)
    (hε : ∀ t ∈ range (M + 1), 0 ≤ ε (M + t))
    (hraw : ∀ t ∈ range (M + 1),
      D.RawExactPatternEstimate (M + t) (ε (M + t)) (remainder (M + t)))
    (hextra : D.RawExtraPrimePatternUpper M Q ε₁ R₁)
    (hF : ∀ n ∈ D.sample, ∀ i ∈ D.shifts,
      F n i ≤ L + primeCountIn Q (n + i))
    (hfirst : 0 < D.rawGoodFirstBound M Q L R q (ε M) (remainder M) ε₁ R₁)
    (hsecond : 0 < D.rawGoodSecondBound M ε remainder) :
    (D.rawGoodFirstBound M Q L R q (ε M) (remainder M) ε₁ R₁) ^ 2 /
        D.rawGoodSecondBound M ε remainder -
        (∑ n ∈ D.sample.filter (fun n => ¬regular n), D.weight n) ≤
      ∑ n ∈ D.sample.filter (fun n => D.goodTupleNumber M F R q n ≠ 0 ∧ regular n),
        D.weight n := by
  have hm := D.goodTuple_mass_from_raw M Q F L R q ε remainder ε₁ R₁
    hM hR hq hε₁ hε hraw hextra hF hfirst hsecond
  have hd := weighted_event_subtraction D.sample D.weight
    (fun n => D.goodTupleNumber M F R q n ≠ 0) (fun n => ¬regular n) D.weight_nonneg
  simp only [not_not] at hd
  linarith

end LambertDigits.Digits.Foundation.Resonant.ArithmeticSieveData
