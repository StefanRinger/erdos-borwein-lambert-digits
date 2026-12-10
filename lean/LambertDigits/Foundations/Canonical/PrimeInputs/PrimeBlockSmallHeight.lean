import LambertDigits.Foundations.Canonical.PrimeInputs.PrimeBlockBounds
import LambertDigits.PrimeInputs.PrimeBlockAbelError
import LambertDigits.PrimeInputs.PrimeMertens

/-!
# (3.59) for nonprincipal characters at small height

The established fixed log² error directly suffices for the required O(1)
bound. No additional o(1) result is asserted.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace LambertDigits.PrimeInputs

/-- The small-height block bound follows from the uniform
character-weighted prime-logarithm bound with one absolute constant. -/
theorem prime_block_small_height_of_prime_log_siegel_walfisz (hLog : primeLogSiegelWalfisz) :
    primeBlockSmallHeight := by
  obtain ⟨C, y₀, hC, hy₀, hbound⟩ := hLog
  have hevent : ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
      |t| < 10 * LambertDigits.Collision.lambda X →
        ‖primeBlockSum χ t (blockLowerBound X) X‖ ≤ 14 * C := by
    filter_upwards [block_lower_bound_tendsto.eventually_ge_atTop y₀,
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      lambda_tendsto.eventually_ge_atTop 1,
      eventually_gt_atTop (1 : ℝ)] with X hY hlog hLambda hX
    intro q hq hqX χ hχ t ht
    have hX0 : 0 < X := lt_trans zero_lt_one hX
    have ha : 1 < blockLowerBound X :=
      (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (hy₀.trans hY)
    have hab : blockLowerBound X ≤ X :=
      exp_log_rpow_le_self hX0 hlog (by norm_num)
    have hloga : 1 ≤ Real.log (blockLowerBound X) := by
      rw [blockLowerBound, Real.log_exp]
      exact Real.one_le_rpow hlog (by norm_num)
    have hqloga : (q : ℝ) ≤ Real.log (blockLowerBound X) := by
      apply hqX.trans
      rw [modulusBound, blockLowerBound, Real.log_exp]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
    have hA : ∀ y ∈ Set.Icc (blockLowerBound X) X,
        ‖primeLogSum χ y - (0 : ℂ) * (y : ℂ)‖ ≤
          C * y / (Real.log y) ^ (2 : ℕ) := by
      intro y hy
      have hqy : (q : ℝ) ≤ Real.log y :=
        hqloga.trans (Real.log_le_log (lt_trans zero_lt_one ha) hy.1)
      have hb := hbound y (hY.trans hy.1) q hq hqy χ
      simpa only [hχ, if_false, zero_mul] using hb
    have herr := prime_block_sum_error_le χ t (0 : ℂ) ha hab hloga hC.le hA
    simp only [zero_mul, sub_zero] at herr
    have hden : LambertDigits.Collision.lambda X ≤ (Real.log (blockLowerBound X)) ^ (2 : ℕ) := by
      have heq : (Real.log (blockLowerBound X)) ^ (2 : ℕ) =
          (Real.log X) ^ (3 / 2 : ℝ) := by
        rw [blockLowerBound, Real.log_exp, ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith : 0 ≤ Real.log X)]
        norm_num
      rw [heq]
      calc
        LambertDigits.Collision.lambda X ≤ Real.log X := Real.log_le_self (by linarith)
        _ = (Real.log X) ^ (1 : ℝ) := by simp
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
    have hdpos : 0 < (Real.log (blockLowerBound X)) ^ (2 : ℕ) :=
      sq_pos_of_pos (by linarith)
    calc
      _ ≤ C * (|t| + 4) / (Real.log (blockLowerBound X)) ^ (2 : ℕ) := herr
      _ ≤ 14 * C := by
        apply (div_le_iff₀ hdpos).mpr
        have hnum : |t| + 4 ≤ 14 * (Real.log (blockLowerBound X)) ^ (2 : ℕ) := by
          nlinarith
        have hm := mul_le_mul_of_nonneg_left hnum hC.le
        nlinarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨14 * C, max (Real.exp (Real.exp 1)) X₀, by positivity,
    le_max_left _ _, ?_⟩
  intro X hX
  exact hX₀ X ((le_max_right _ _).trans hX)

/-- The small-height range of (3.59) is fully reduced to the standard
literature input Siegel–Walfisz. -/
theorem prime_block_small_height_of_siegel_walfisz (hSW : SiegelWalfisz) :
    primeBlockSmallHeight :=
  prime_block_small_height_of_prime_log_siegel_walfisz
    (prime_log_siegel_walfisz_of_siegel_walfisz hSW)

#print axioms prime_block_small_height_of_siegel_walfisz

end LambertDigits.PrimeInputs
