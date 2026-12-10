import LambertDigits.Applications.Extensions.D4ParityCRT
import LambertDigits.Applications.Extensions.OddPrimeSquares

/-! Finite parity bias and its actual arithmetic limit. -/
noncomputable section
open Finset Filter LambertDigits.Partial
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the finite
product lower bound uses only nonnegative defects at most one. -/
theorem oneSubFiniteSumLeProduct {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  revert hx
  induction S using Finset.induction_on with
  | empty => intro hx; simp
  | @insert i S hi ih =>
      intro hx
      have hxi := hx i (mem_insert_self i S)
      have hxs : ∀ j ∈ S, 0 ≤ x j ∧ x j ≤ 1 :=
        fun j hj => hx j (mem_insert_of_mem hj)
      have hind := ih hxs
      have hsum : 0 ≤ ∑ j ∈ S, x j := sum_nonneg (fun j hj => (hxs j hj).1)
      have hmul := mul_le_mul_of_nonneg_left hind (sub_nonneg.mpr hxi.2)
      rw [sum_insert hi, prod_insert hi]
      nlinarith [mul_nonneg hxi.1 hsum]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), every prime-square
defect used in the finite product is between zero and one. -/
theorem primeReciprocalSquareTwiceBounds {p : ℕ} (hp : p.Prime) :
    0 ≤ 2 * (p : ℝ)⁻¹ ^ 2 ∧ 2 * (p : ℝ)⁻¹ ^ 2 ≤ 1 := by
  have hx0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hx : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p)
  have hx2 := pow_le_pow_left₀ hx0 hx 2
  constructor
  · positivity
  · norm_num at hx2
    nlinarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the finite
product of all actual odd-prime parity factors is at least four ninths. -/
theorem d4OddCappedParityProductLower (P k : ℕ) (hk : 2 ≤ k) :
    4 / 9 ≤ ∏ p ∈ P.primesLE.erase 2,
      cappedGeometricMean (p : ℝ)⁻¹ d4LocalParitySign k := by
  let S := P.primesLE.erase 2
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_erase.mp hp).2
  have hsum : (∑ p ∈ S, (p : ℝ)⁻¹ ^ 2) ≤ 5 / 18 := by
    simpa only [one_div, inv_pow] using oddPrimeReciprocalSquareSumLe P
  have hsum2 : (∑ p ∈ S, 2 * (p : ℝ)⁻¹ ^ 2) ≤ 5 / 9 := by
    rw [← mul_sum]
    linarith
  have hprod := oneSubFiniteSumLeProduct S (fun p => 2 * (p : ℝ)⁻¹ ^ 2)
    (fun p hpS => primeReciprocalSquareTwiceBounds (hp p hpS))
  have hmajor : (∏ p ∈ S, (1 - 2 * (p : ℝ)⁻¹ ^ 2)) ≤
      ∏ p ∈ S, cappedGeometricMean (p : ℝ)⁻¹ d4LocalParitySign k := by
    apply prod_le_prod₀
    · intro p hpS
      exact sub_nonneg.mpr (primeReciprocalSquareTwiceBounds (hp p hpS)).2
    · intro p hpS
      exact d4OddCappedParityLower (hp p hpS) hk
  linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), every sufficiently
retained finite original phase mean already has the paper's negative bias. -/
theorem d4CappedParityDifferenceLe (P k : ℕ) (hP : 2 ≤ P) (hk : 2 ≤ k) :
    d4CappedParityDifference P k ≤ -1 / 9 := by
  rw [d4CappedParityDifferenceFactorization P k hP (by omega)]
  have hodd := d4OddCappedParityProductLower P k hk
  have hodd0 : 0 ≤ ∏ p ∈ P.primesLE.erase 2,
      cappedGeometricMean (p : ℝ)⁻¹ d4LocalParitySign k := by linarith
  calc
    _ ≤ (-1 / 4) * ∏ p ∈ P.primesLE.erase 2,
        cappedGeometricMean (p : ℝ)⁻¹ d4LocalParitySign k :=
      mul_le_mul_of_nonneg_right (d4TwoCappedParityUpper hk) hodd0
    _ ≤ (-1 / 4 : ℝ) * (4 / 9) :=
      mul_le_mul_of_nonpos_left hodd (by norm_num)
    _ = _ := by norm_num

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the actual full
arithmetic phase masses satisfy pi_0-pi_1 <= -1/9 after both caps are removed. -/
theorem d4ParityMassDifferenceLe :
    d4ParityMass 0 - d4ParityMass 1 ≤ -1 / 9 := by
  apply le_of_tendsto d4CappedParityDifferenceTendsto
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with P hP
  exact d4CappedParityDifferenceLe P (2 * P) hP (by omega)

end LambertDigits.Applications.Extensions
