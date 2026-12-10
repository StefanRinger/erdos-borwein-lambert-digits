import LambertDigits.Pisot.Twist.PrimeBinet
import LambertDigits.Pisot.Twist.GoldenField

/-! # The genuine Fibonacci and Lucas specializations and their quadratic field -/

noncomputable section

namespace LambertDigits.Pisot.Twist

theorem primeUSeries_one_neg_one (A : Set ℕ) :
    primeUSeries 1 (-1) A = fibonacciPrimeSeries A := by
  unfold primeUSeries fibonacciPrimeSeries
  apply tsum_congr
  intro p
  by_cases hp : (p : ℕ) ∈ A
  · simp only [if_pos hp, LambertDigits.NumberFields.Quadratic.quadraticU_one_neg_one, Int.cast_natCast]
  · simp [hp]

theorem primeVSeries_one_neg_one (A : Set ℕ) :
    primeVSeries 1 (-1) A = lucasPrimeSeries A := rfl

theorem lucasNumbers_zero : lucasNumbers 0 = 2 := rfl

theorem lucasNumbers_one : lucasNumbers 1 = 1 := rfl

theorem lucasNumbers_recurrence (n : ℕ) :
    lucasNumbers (n + 2) = lucasNumbers (n + 1) + lucasNumbers n := by
  simp [lucasNumbers, LambertDigits.Pisot.Transfer.quadraticV]

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.primeUSeries_one_neg_one
#print axioms LambertDigits.Pisot.Twist.primeVSeries_one_neg_one
#print axioms LambertDigits.Pisot.Twist.lucasNumbers_recurrence
#print axioms LambertDigits.Pisot.Twist.adjoin_goldenRatio_eq_adjoin_sqrt_five
