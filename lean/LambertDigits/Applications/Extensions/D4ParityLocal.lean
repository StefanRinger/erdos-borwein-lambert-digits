import LambertDigits.Partial.CappedPrimeProducts
import LambertDigits.Applications.Extensions.CarryPhaseTypeLabels

/-! Finite valuation signs for Proposition.
-/
noncomputable section
open Finset LambertDigits.Partial
open scoped Classical BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), shifting the exact
finite geometric distribution leaves its final tail atom intact. -/
theorem cappedGeometricMeanShift (x : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    cappedGeometricMean x f (k + 1) =
      (1 - x) * f 0 + x * cappedGeometricMean x (fun v => f (v + 1)) k := by
  unfold cappedGeometricMean
  rw [sum_range_succ']
  simp only [pow_zero, mul_one]
  have hs : (∑ v ∈ range k, f (v + 1) * x ^ (v + 1)) =
      x * ∑ v ∈ range k, f (v + 1) * x ^ v := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [pow_succ]
    ring
  rw [hs, pow_succ]
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the capped
geometric average preserves the interval [-1,1]. -/
theorem cappedGeometricMeanBounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ v, -1 ≤ f v ∧ f v ≤ 1) (k : ℕ) :
    -1 ≤ cappedGeometricMean x f k ∧ cappedGeometricMean x f k ≤ 1 := by
  induction k generalizing f with
  | zero => simpa [cappedGeometricMean] using hf 0
  | succ k ih =>
      rw [cappedGeometricMeanShift]
      have htail := ih (fun v => f (v + 1)) (fun v => hf (v + 1))
      have h0 := mul_le_mul_of_nonneg_left (hf 0).1 (sub_nonneg.mpr hx1)
      have h1 := mul_le_mul_of_nonneg_left (hf 0).2 (sub_nonneg.mpr hx1)
      have ht0 := mul_le_mul_of_nonneg_left htail.1 hx0
      have ht1 := mul_le_mul_of_nonneg_left htail.2 hx0
      constructor <;> nlinarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the first two
valuation atoms and the remaining capped distribution are exact. -/
theorem cappedGeometricMeanFirstTwo (x : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    cappedGeometricMean x f (k + 2) =
      (1 - x) * (f 0 + x * f 1) +
        x ^ 2 * cappedGeometricMean x (fun v => f (v + 2)) k := by
  rw [show k + 2 = (k + 1) + 1 by omega, cappedGeometricMeanShift,
    cappedGeometricMeanShift]
  simp only [Nat.zero_add, Nat.add_assoc]
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), a negative initial
atom at probability one half dominates any remaining signs. -/
theorem cappedHalfMeanNonpositive (f : ℕ → ℝ)
    (hf : ∀ v, -1 ≤ f v ∧ f v ≤ 1) (hzero : f 0 = -1) (k : ℕ) :
    cappedGeometricMean (1 / 2) f k ≤ 0 := by
  cases k with
  | zero => simp [cappedGeometricMean, hzero]
  | succ k =>
      rw [cappedGeometricMeanShift, hzero]
      have htail := (cappedGeometricMeanBounds
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (fun v => f (v + 1)) (fun v => hf (v + 1)) k).2
      linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the zero-valuation
local coefficient is one and has extracted exponent zero. -/
theorem d4LocalExponentZero : d4LocalExponent 0 = 0 := by
  simp [d4LocalExponent]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), d4 at the second
prime power is ten and its extracted exponent is one. -/
theorem d4LocalExponentTwo : d4LocalExponent 2 = 1 := by
  have hval : Nat.multichoose 4 2 = 2 * 5 := by
    norm_num [Nat.multichoose_eq, Nat.choose_two_right]
  unfold d4LocalExponent
  rw [hval, Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 5 ≠ 0)]
  simp [Nat.prime_two.factorization, (by decide : Nat.Prime 5).factorization]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the actual local
exponent parity sign. -/
def d4LocalParitySign (v : ℕ) : ℝ := (-1) ^ d4LocalExponent v

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), source parity
changes only the zero valuation at the prime two. -/
def d4TwoParitySign (v : ℕ) : ℝ :=
  if v = 0 then -1 else d4LocalParitySign v

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the true local
factor including the source sign at the prime two. -/
def d4PrimeParitySign (p v : ℕ) : ℝ :=
  if p = 2 then d4TwoParitySign v else d4LocalParitySign v

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), all local
exponent signs lie in the closed interval [-1,1]. -/
theorem d4LocalParitySignBounds (v : ℕ) :
    -1 ≤ d4LocalParitySign v ∧ d4LocalParitySign v ≤ 1 := by
  rcases neg_one_pow_eq_or ℝ (d4LocalExponent v) with h | h <;>
    simp [d4LocalParitySign, h]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the modified
two-adic signs also lie in [-1,1]. -/
theorem d4TwoParitySignBounds (v : ℕ) :
    -1 ≤ d4TwoParitySign v ∧ d4TwoParitySign v ≤ 1 := by
  by_cases hv : v = 0
  · simp [d4TwoParitySign, hv]
  · simpa [d4TwoParitySign, hv] using d4LocalParitySignBounds v

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the first three
actual local signs are 1,1,-1. -/
theorem d4LocalParitySignInitial :
    d4LocalParitySign 0 = 1 ∧ d4LocalParitySign 1 = 1 ∧
      d4LocalParitySign 2 = -1 := by
  simp [d4LocalParitySign, d4LocalExponentZero, d4LocalExponentOne,
    d4LocalExponentTwo]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), every retained
odd-prime factor is at least 1-2/p², uniformly in the valuation cap. -/
theorem d4OddCappedParityLower {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    1 - 2 * (p : ℝ)⁻¹ ^ 2 ≤
      cappedGeometricMean (p : ℝ)⁻¹ d4LocalParitySign k := by
  let j := k - 2
  have hkj : k = j + 2 := by dsimp [j]; omega
  have hx0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hx1 : (p : ℝ)⁻¹ ≤ 1 := by
    simpa [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p)
  have htail := (cappedGeometricMeanBounds hx0 hx1
    (fun v => d4LocalParitySign (v + 2))
    (fun v => d4LocalParitySignBounds (v + 2)) j).1
  rw [hkj, cappedGeometricMeanFirstTwo,
    d4LocalParitySignInitial.1, d4LocalParitySignInitial.2.1]
  have hm := mul_le_mul_of_nonneg_left htail (sq_nonneg ((p : ℝ)⁻¹))
  nlinarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the actual
two-adic capped factor is at most -1/4 at every cap at least two. -/
theorem d4TwoCappedParityUpper {k : ℕ} (hk : 2 ≤ k) :
    cappedGeometricMean (1 / 2) d4TwoParitySign k ≤ -1 / 4 := by
  let j := k - 2
  have hkj : k = j + 2 := by dsimp [j]; omega
  have htail := cappedHalfMeanNonpositive
    (fun v => d4TwoParitySign (v + 2))
    (fun v => d4TwoParitySignBounds (v + 2))
    (by simpa [d4TwoParitySign] using d4LocalParitySignInitial.2.2) j
  rw [hkj, cappedGeometricMeanFirstTwo]
  have hzero : d4TwoParitySign 0 = -1 := by simp [d4TwoParitySign]
  have hone : d4TwoParitySign 1 = 1 := by
    simpa [d4TwoParitySign] using d4LocalParitySignInitial.2.1
  rw [hzero, hone]
  nlinarith

end LambertDigits.Applications.Extensions
