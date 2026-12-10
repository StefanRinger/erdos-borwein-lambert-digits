import LambertDigits.Applications.Extensions.D4MomentApproximation
import LambertDigits.Applications.Extensions.D4CappedUnitFactorization
import LambertDigits.Applications.Extensions.D4LocalMoment
import LambertDigits.Applications.Extensions.OddPrimeSquares

/-! Actual capped unit marks factor through the finite CRT.
The final numerical input is the finite odd-prime square-reciprocal bound
shared with the parity calculation. -/

noncomputable section
open Finset Filter LambertDigits.Binary LambertDigits.Partial
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual finite
mark mean equals the product of the exact capped geometric means. -/
theorem d4CappedUnitMomentProduct (P k : ℕ) :
    d4CappedUnitMoment P k =
      ∏ p ∈ P.primesLE, cappedGeometricMean (p : ℝ)⁻¹
        (fun v => (d4LocalUnit v : ℝ)) k := by
  let Q : ℕ := ∏ p ∈ P.primesLE, p ^ (k + 1)
  let f : ℕ → ℝ := fun n => ∏ p ∈ P.primesLE,
    (d4LocalUnit (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) : ℝ)
  have hQ : 0 < Q := prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
  have hperiod (n : ℕ) : f (n + Q) = f n := by
    apply prod_congr rfl
    intro p hp
    have hdiv : p ^ (k + 1) ∣ Q := dvd_prod_of_mem _ hp
    rw [LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_of_modEq hdiv
      (show Nat.ModEq Q (n + Q) n by simp [Nat.ModEq])]
  have he : d4CappedUnitMoment P k = LambertDigits.Arithmetic.Model.residueAverage (2 * Q) f := by
    unfold d4CappedUnitMoment
    congr 1
    funext n
    rw [d4CappedTypeUnitProduct, Nat.cast_prod]
  rw [he]
  have hmean := LambertDigits.Arithmetic.Model.residueAverage_period_dvd hQ (by omega : 0 < 2 * Q)
    (dvd_mul_left Q 2) f hperiod 0
  simp only [Nat.add_zero] at hmean
  rw [hmean]
  exact cappedPrimeProductMean P.primesLE
    (fun p hp => Nat.prime_of_mem_primesLE hp) k (fun _ v => (d4LocalUnit v : ℝ))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), local actual
capped first moments are nonnegative for every prime. -/
theorem d4CappedPrimeMomentNonnegative {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ cappedGeometricMean (p : ℝ)⁻¹ (fun v => (d4LocalUnit v : ℝ)) k := by
  have hpReal : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hx : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hxOne : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpReal
  unfold cappedGeometricMean
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hxOne)
      (sum_nonneg (fun v hv => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))))
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
odd-prime capped moment has the explicit exponential majorant. -/
theorem d4CappedOddPrimeMomentLe {p : ℕ} (hp : p.Prime) (hpTwo : p ≠ 2) (k : ℕ) :
    cappedGeometricMean (p : ℝ)⁻¹ (fun v => (d4LocalUnit v : ℝ)) k ≤
      Real.exp ((123 / 8) * (p : ℝ)⁻¹ ^ 2) := by
  have hpThree : (3 : ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
  have hx : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hxThird : (p : ℝ)⁻¹ ≤ 1 / 3 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hpThree
  have hxOne : (p : ℝ)⁻¹ < 1 := by linarith
  calc
    _ ≤ d4LocalMomentBound (p : ℝ)⁻¹ := d4CappedLocalMomentLe hx hxOne k
    _ ≤ 1 + (123 / 8) * (p : ℝ)⁻¹ ^ 2 := d4LocalMomentBoundThird hx hxThird
    _ ≤ _ := by linarith [Real.add_one_le_exp ((123 / 8) * (p : ℝ)⁻¹ ^ 2)]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual finite
CRT moment has the literal uniform bound from the finite odd-prime
square-reciprocal estimate. -/
theorem d4CappedUnitMomentBoundOfPrimeSum (P k : ℕ) (hP : 2 ≤ P)
    (hsum : (∑ p ∈ P.primesLE.erase 2, (p : ℝ)⁻¹ ^ 2) ≤ 5 / 18) :
    d4CappedUnitMoment P k ≤ d4FullMomentConstant := by
  let F : ℕ → ℝ := fun p => cappedGeometricMean (p : ℝ)⁻¹
    (fun v => (d4LocalUnit v : ℝ)) k
  have htwo : 2 ∈ P.primesLE := Nat.mem_primesLE.mpr ⟨hP, Nat.prime_two⟩
  have htwoBound : F 2 ≤ 29 / 4 := by
    have h := d4CappedLocalMomentLe (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1) k
    rw [d4LocalMomentBoundHalf] at h
    simpa [F] using h
  have hprodNonneg : 0 ≤ ∏ p ∈ P.primesLE.erase 2, F p :=
    prod_nonneg (fun p hp => d4CappedPrimeMomentNonnegative
      (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2) k)
  have hprod : (∏ p ∈ P.primesLE.erase 2, F p) ≤ Real.exp (205 / 48) := by
    calc
      _ ≤ ∏ p ∈ P.primesLE.erase 2, Real.exp ((123 / 8) * (p : ℝ)⁻¹ ^ 2) := by
        apply prod_le_prod₀
        · intro p hp
          exact d4CappedPrimeMomentNonnegative
            (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2) k
        · intro p hp
          exact d4CappedOddPrimeMomentLe
            (Nat.prime_of_mem_primesLE (mem_erase.mp hp).2) (mem_erase.mp hp).1 k
      _ = Real.exp (∑ p ∈ P.primesLE.erase 2, (123 / 8) * (p : ℝ)⁻¹ ^ 2) := by
        rw [Real.exp_sum]
      _ ≤ Real.exp (205 / 48) := by
        apply Real.exp_le_exp.mpr
        rw [← mul_sum]
        nlinarith
  rw [d4CappedUnitMomentProduct]
  change (∏ p ∈ P.primesLE, F p) ≤ d4FullMomentConstant
  rw [← mul_prod_erase P.primesLE F htwo]
  calc
    _ ≤ (29 / 4) * ∏ p ∈ P.primesLE.erase 2, F p :=
      mul_le_mul_of_nonneg_right htwoBound hprodNonneg
    _ ≤ (29 / 4) * Real.exp (205 / 48) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := rfl

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual finite
first moment has the literal uniform bound, with its odd-prime sum
discharged by the same elementary estimate as the parity calculation. -/
theorem d4CappedUnitMomentBound (P k : ℕ) (hP : 2 ≤ P) :
    d4CappedUnitMoment P k ≤ d4FullMomentConstant := by
  apply d4CappedUnitMomentBoundOfPrimeSum P k hP
  simpa only [one_div, inv_pow] using oddPrimeReciprocalSquareSumLe P

end LambertDigits.Applications.Extensions
