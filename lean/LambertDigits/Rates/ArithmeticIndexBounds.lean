import LambertDigits.Rates.ArithmeticModel
import LambertDigits.Normality.Divergence.Exponential.ActiveParameters

/-! Literal divisibility and read-offset bounds at the optimized cutoff. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.Resonant
open scoped Topology Classical

namespace LambertDigits.Rates.Arithmetic

variable {a : ℕ}

def T (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (B Y : ℕ) : ℕ := D d Y * (J d B Y + 1)

theorem Q_prime_support (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) :
    ∀ p ∈ (Q d Y).factorization.support, p ≤ D d Y := by
  intro p hp
  rw [Nat.support_factorization] at hp
  exact dilationCRTModulus_prime_support (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

theorem Q_prime_power (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) {p : ℕ}
    (hp : p ∈ smallPrimeWindow (D d Y)) : D d Y < p ^ (Q d Y).factorization p :=
  dilationCRTModulus_small_prime_power (mem_smallPrimeWindow.mp hp).1
    (mem_smallPrimeWindow.mp hp).2

theorem dilation_dvd_Q (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) {r : ℕ}
    (hr : r ∈ Ioc (D d Y / 2) (D d Y)) : r ∣ Q d Y :=
  dvd_dilationCRTModulus (by have := (mem_Ioc.mp hr).1; omega) (mem_Ioc.mp hr).2

theorem T_le_N_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, T d B Y ≤ N d Y := by
  filter_upwards [(d.truncationLengthNat_div_scale_tendsto_zero hB).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (2 : ℕ)] with Y hJ hY
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hb := (div_le_iff₀ hYpos).mp hJ
  have hj : d.truncationLengthNat B Y + 1 ≤ Y := by
    have hr : (d.truncationLengthNat B Y : ℝ) + 1 ≤ (Y : ℝ) := by linarith
    exact_mod_cast hr
  exact Nat.mul_le_mul_left (D d Y) hj

end LambertDigits.Rates.Arithmetic
