import LambertDigits.Pisot.Transfer.LambertIdentity
import LambertDigits.Digits.Laws.Arithmetic

/-! The two literal positive-index Lambert identities in Equation (1.1).
The finite omega/card adapter follows LambertDigits.Arithmetic.Model.array_omega_eq_card.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: intro:lambert (Equation (1.1)), the full positive-index
Lambert identity, in the slightly stronger real-base form. -/
theorem lambertDivisorIdentity {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ+, 1 / (β ^ (n : ℕ) - 1)) =
      ∑' n : ℕ+, (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n : ℕ) : ℝ) / β ^ (n : ℕ) := by
  simpa only [LambertDigits.Pisot.Transfer.erdosBorweinBeta, LambertDigits.Pisot.Geometry.betaSeries,
    LambertDigits.Resonance.ZeroBlocks.tauCoefficients, Int.cast_natCast] using
    (LambertDigits.Pisot.Transfer.betaSeries_tau_eq_erdosBorweinBeta hβ).symm

def primeIndicatorCoefficient (n : ℕ) : ℤ := if n.Prime then 1 else 0

/-- Paper: intro:lambert (Equation (1.1)), the literal coefficient is
the number of distinct prime divisors, including Mathlib's convention at zero. -/
theorem primeIndicatorDivisorSum (n : ℕ) :
    LambertDigits.Pisot.Geometry.fullDivisorSum primeIndicatorCoefficient n = (LambertDigits.Digits.Laws.omega n : ℤ) := by
  have hcard : LambertDigits.Digits.Laws.omega n = n.primeFactors.card := by
    simp only [LambertDigits.Digits.Laws.omega, ArithmeticFunction.cardDistinctFactors_apply,
      Nat.primeFactors, List.card_toFinset]
  rw [hcard]
  unfold LambertDigits.Pisot.Geometry.fullDivisorSum primeIndicatorCoefficient
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Nat.primeFactors_eq_to_filter_divisors_prime]

/-- Exact reindexing between positive prime indices and Nat.Primes. -/
def positivePrimeEquiv : {n : ℕ+ // Nat.Prime (n : ℕ)} ≃ Nat.Primes where
  toFun n := ⟨n.val.val, n.property⟩
  invFun p := ⟨⟨p.val, p.property.pos⟩, p.property⟩
  left_inv := by
    intro n
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro p
    apply Subtype.ext
    rfl

/-- Paper: intro:lambert (Equation (1.1)), the prime-index Lambert
identity with its actual ω coefficients and exactly the positive indices. -/
theorem lambertPrimeIdentity {β : ℝ} (hβ : 1 < β) :
    (∑' p : Nat.Primes, 1 / (β ^ (p : ℕ) - 1)) =
      ∑' n : ℕ+, (LambertDigits.Digits.Laws.omega (n : ℕ) : ℝ) / β ^ (n : ℕ) := by
  have hbound : ∀ n : ℕ, 1 ≤ n → |(primeIndicatorCoefficient n : ℝ)| ≤ 1 := by
    intro n _
    by_cases hn : n.Prime <;> simp [primeIndicatorCoefficient, hn]
  have hfull := LambertDigits.Pisot.Transfer.betaSeries_fullDivisorSum_eq_lambert_of_bounded hβ hbound
  have hcoeff : LambertDigits.Pisot.Geometry.fullDivisorSum primeIndicatorCoefficient =
      (fun n => (LambertDigits.Digits.Laws.omega n : ℤ)) := funext primeIndicatorDivisorSum
  rw [hcoeff] at hfull
  calc
    _ = ∑' a : {n : ℕ+ // Nat.Prime (n : ℕ)},
        1 / (β ^ (a.val : ℕ) - 1) :=
      (positivePrimeEquiv.tsum_eq (fun p : Nat.Primes =>
        1 / (β ^ (p : ℕ) - 1))).symm
    _ = ∑' a : ℕ+, if Nat.Prime (a : ℕ) then 1 / (β ^ (a : ℕ) - 1) else 0 := by
      convert (tsum_subtype {a : ℕ+ | Nat.Prime (a : ℕ)}
        (fun a : ℕ+ => 1 / (β ^ (a : ℕ) - 1))) using 1 <;> congr 1
      funext a
      by_cases ha : Nat.Prime (a : ℕ) <;> simp [Set.indicator_apply, ha]
    _ = LambertDigits.Pisot.Geometry.betaSeries β (fun n => (LambertDigits.Digits.Laws.omega n : ℤ)) := by
      rw [hfull]
      apply tsum_congr
      intro a
      by_cases ha : Nat.Prime (a : ℕ) <;> simp [primeIndicatorCoefficient, ha]
    _ = _ := by simp only [LambertDigits.Pisot.Geometry.betaSeries, Int.cast_natCast]

/-- Paper: intro:lambert (Equation (1.1)), both identities in every
integer base B >= 2. -/
theorem introductoryLambertIdentities (B : ℕ) (hB : 2 ≤ B) :
    ((∑' n : ℕ+, 1 / ((B : ℝ) ^ (n : ℕ) - 1)) =
      ∑' n : ℕ+, (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) ∧
    ((∑' p : Nat.Primes, 1 / ((B : ℝ) ^ (p : ℕ) - 1)) =
      ∑' n : ℕ+, (LambertDigits.Digits.Laws.omega (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  exact ⟨lambertDivisorIdentity hb, lambertPrimeIdentity hb⟩

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.lambertDivisorIdentity
#print axioms LambertDigits.Foundations.Analytic.primeIndicatorDivisorSum
#print axioms LambertDigits.Foundations.Analytic.lambertPrimeIdentity
#print axioms LambertDigits.Foundations.Analytic.introductoryLambertIdentities
