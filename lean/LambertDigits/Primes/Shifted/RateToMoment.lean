import LambertDigits.Primes.Shifted.LevelDecay
import LambertDigits.Primes.Shifted.DyadicMoments
import LambertDigits.Divisors.UniformMoment

/-! # Multiples rates imply the whole large-divisor moment

The exponent range is the printed one. Dyadic level summation replaces
the layer-cake integral, with the same two probability estimates and no
stronger coefficientwise summability assumption.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Primes.Shifted

/-- `lem:rate-to-moment`: a harmless initial extension of
the logarithmic small-event control.
-/
def smallEventControl (c C : ℝ) (R : ℕ) : ℝ :=
  if 3 ≤ R then C * (Real.log (R : ℝ)) ^ (-c) else 1

/-- `lem:rate-to-moment`: positivity of the uniform
small-event control, including its finite initial part.
-/
theorem smallEventControl_nonneg {c C : ℝ} (hC : 0 ≤ C) (R : ℕ) :
    0 ≤ smallEventControl c C R := by
  unfold smallEventControl
  split_ifs with hR
  · apply mul_nonneg hC
    apply Real.rpow_nonneg
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  · positivity

/-- `lem:rate-to-moment`: a positive logarithmic rate
gives a vanishing uniform small-event control.
-/
theorem smallEventControl_tendsto_zero {c C : ℝ} (hc : 0 < c) :
    Tendsto (smallEventControl c C) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop hc).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul C
  have heq : ∀ᶠ R : ℕ in atTop,
      C * (Real.log (R : ℝ)) ^ (-c) = smallEventControl c C R := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with R hR
    simp [smallEventControl, hR]
  simpa only [mul_zero, Function.comp_def] using h.congr' heq

/-- `lem:rate-to-moment`: every positive tail level obeys
the same vanishing small-event bound.
-/
theorem tailLevelCount_small_control {S : Set ℕ} {c C : ℝ}
    (hrate : ∀ X Y : ℕ, 3 ≤ Y → (multiplesCount S X Y : ℝ) ≤
      C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-c))
    (R X : ℕ) {k : ℕ} (hk : 0 < k) :
    (tailLevelCount S R X k : ℝ) ≤ smallEventControl c C R * X := by
  by_cases hR : 3 ≤ R
  · have hcard : (tailLevelCount S R X k : ℝ) ≤ multiplesCount S X R :=
      by exact_mod_cast tailLevelCount_le_multiples S R X hk
    exact (hcard.trans (hrate X R hR)).trans_eq (by simp [smallEventControl, hR]; ring)
  · have hcard : tailLevelCount S R X k ≤ X := by
      simpa only [tailLevelCount, Nat.card_Icc, Nat.add_sub_cancel] using
        card_le_card (filter_subset (fun n => k ≤ divisorTailCount S R n) (Icc 1 X))
    simpa only [smallEventControl, if_neg hR, one_mul] using
      (Nat.cast_le (α := ℝ)).mpr hcard

/-- `lem:rate-to-moment`: the full divisor-tail moment
follows from the multiples rate for every printed fractional exponent.
-/
theorem hasLargeDivisorMoment_of_multiples_rate {S : Set ℕ} {c α : ℝ}
    (hS : HasMultiplesRate S c) (hα : 0 < α) (hαc : α < min c 1 / 2) :
    LambertDigits.Divisors.HasLargeDivisorMoment (indicatorCoefficients S) α := by
  have hc : 0 < c := by linarith [min_le_left c 1]
  obtain ⟨B, hB, hpower⟩ := tailLevelCount_power_bound hc hS
  obtain ⟨C, hC, hrate⟩ := hS
  let A := smallEventControl c C
  refine ⟨fun R => dyadicMoment α (min c 1 / 2) (A R) B, ?_, ?_⟩
  · exact dyadicMoment_tendsto_zero hαc hB.le
      (smallEventControl_nonneg hC.le) (smallEventControl_tendsto_zero hc)
  · intro R X
    simp_rw [positiveDivisorTail_indicator]
    apply finite_rpow_le_dyadicMoment (Icc 1 X) (divisorTailCount S R)
      hα hαc (smallEventControl_nonneg hC.le R) hB.le (Nat.cast_nonneg X)
    · intro j
      exact tailLevelCount_small_control hrate R X (by positivity : 0 < 2^j)
    · intro j
      have h := hpower R X (2^j) (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2))
      have he : (((2^j : ℕ) : ℝ)) ^ (-(min c 1 / 2)) =
          ((2 : ℝ) ^ (-(min c 1 / 2))) ^ j := by
        rw [Nat.cast_pow, Nat.cast_ofNat,
          ← Real.rpow_natCast_mul (by norm_num), mul_comm,
          Real.rpow_mul_natCast (by norm_num)]
      simpa only [tailLevelCount, he] using h

/-- `lem:rate-to-moment`: the same conclusion with the
literal real-prefix supremum from the paper.
-/
theorem hasUniformTailMoment_of_multiples_rate {S : Set ℕ} {c α : ℝ}
    (hS : HasMultiplesRate S c) (hα : 0 < α) (hαc : α < min c 1 / 2) :
    LambertDigits.Divisors.HasUniformTailMoment (indicatorCoefficients S) α :=
  (LambertDigits.Divisors.hasUniformTailMoment_iff _ _).mpr
    (hasLargeDivisorMoment_of_multiples_rate hS hα hαc)

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.smallEventControl_nonneg
#print axioms LambertDigits.Primes.Shifted.smallEventControl_tendsto_zero
#print axioms LambertDigits.Primes.Shifted.tailLevelCount_small_control
#print axioms LambertDigits.Primes.Shifted.hasLargeDivisorMoment_of_multiples_rate
#print axioms LambertDigits.Primes.Shifted.hasUniformTailMoment_of_multiples_rate
