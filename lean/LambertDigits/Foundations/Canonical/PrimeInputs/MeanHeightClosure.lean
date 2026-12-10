import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.PrimeInputs.PrimeMertens
import LambertDigits.PrimeInputs.MeanParameter
import LambertDigits.PrimeInputs.MeanHeight
import LambertDigits.PrimeInputs.PrimeBlockAbelError
import LambertDigits.Foundations.Canonical.PrimeInputs.PrimeBlockBounds

/-!
# Completing the medium-height principal-character case from Siegel–Walfisz

The consequence of the progression theorem giving a prime-logarithm error
is used in full. Partial summation costs at most 14E, and the oscillatory
main integral at most 2. The conclusion holds uniformly for all moduli
and real heights in the paper's range.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- Medium-height principal-character block from the established
prime-logarithm consequence of SW. The constant `14E+2` and the output
threshold are absolute. -/
theorem prime_block_mean_height_of_prime_log_siegel_walfisz
    (hPL : primeLogSiegelWalfisz) : primeBlockMeanHeight := by
  obtain ⟨E, y₀, hE, hy₀, hprim⟩ := hPL
  have hevent : ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ modulusBound X → ∀ t : ℝ,
        (Real.log X) ^ (-1 / 2 : ℝ) ≤ |t| →
        |t| < 10 * LambertDigits.Collision.lambda X →
        ‖primeBlockSum (1 : DirichletCharacter ℂ q) t
          (meanLowerBound X) (X ^ (2 : ℕ))‖ ≤ 14 * E + 2 := by
    filter_upwards [mean_lower_bound_tendsto.eventually_ge_atTop y₀,
      eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      lambda_tendsto.eventually_ge_atTop 1] with X hyX hX hlog hl
    intro q hq hqQ t htlo hthi
    have hXpos : 0 < X := zero_lt_one.trans hX
    have haexp : Real.exp 1 ≤ meanLowerBound X := hy₀.trans hyX
    have ha : 1 < meanLowerBound X :=
      (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le haexp
    have hloga : 1 ≤ Real.log (meanLowerBound X) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) haexp
    have hab : meanLowerBound X ≤ X ^ (2 : ℕ) :=
      (exp_log_rpow_le_self hXpos hlog (by norm_num)).trans (by nlinarith)
    have hA : ∀ y ∈ Set.Icc (meanLowerBound X) (X ^ (2 : ℕ)),
        ‖primeLogSum (1 : DirichletCharacter ℂ q) y - (1 : ℂ) * (y : ℂ)‖ ≤
          E * y / (Real.log y) ^ (2 : ℕ) := by
      intro y hy
      have hqy : (q : ℝ) ≤ Real.log y :=
        (hqQ.trans (modulus_bound_le_log_mean hlog)).trans
          (Real.log_le_log (zero_lt_one.trans ha) hy.1)
      simpa only [if_pos rfl, ite_true, one_mul] using
        hprim y (hyX.trans hy.1) q hq hqy (1 : DirichletCharacter ℂ q)
    have herror : ‖primeBlockSum (1 : DirichletCharacter ℂ q) t
        (meanLowerBound X) (X ^ (2 : ℕ)) -
        (∫ y in Set.Ioc (meanLowerBound X) (X ^ (2 : ℕ)), primeAbelWeight t y)‖ ≤
        14 * E := by
      have hh := prime_block_sum_error_le (1 : DirichletCharacter ℂ q) t (1 : ℂ)
        ha hab hloga hE.le hA
      simp only [one_mul] at hh
      exact hh.trans (mean_error_le hX hl hE.le hthi)
    have hden := mean_denominator_lower hX htlo
    have hdenpos : 0 < |t| * Real.log (meanLowerBound X) :=
      zero_lt_one.trans_le hden
    have hint : ‖∫ y in Set.Ioc (meanLowerBound X) (X ^ (2 : ℕ)),
        primeAbelWeight t y‖ ≤ 2 := by
      exact (norm_integral_prime_abel_weight_le (mean_height_ne_zero hX htlo) ha hab).trans
        ((div_le_iff₀ hdenpos).mpr (by linarith))
    exact (norm_le_norm_sub_add
      (primeBlockSum (1 : DirichletCharacter ℂ q) t (meanLowerBound X) (X ^ (2 : ℕ)))
      (∫ y in Set.Ioc (meanLowerBound X) (X ^ (2 : ℕ)), primeAbelWeight t y)).trans
        (add_le_add herror hint)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨14 * E + 2, max (Real.exp (Real.exp 1)) X₀, by linarith,
    le_max_left _ _, ?_⟩
  intro X hX q hq hqQ t htlo hthi
  exact hX₀ X ((le_max_right _ _).trans hX) q hq hqQ t htlo hthi

/-- The medium-height principal-character block needs only the explicitly
cited progression form of Siegel–Walfisz. -/
theorem prime_block_mean_height_of_siegel_walfisz
    (hSW : SiegelWalfisz) : primeBlockMeanHeight :=
  prime_block_mean_height_of_prime_log_siegel_walfisz
    (prime_log_siegel_walfisz_of_siegel_walfisz hSW)

#print axioms prime_block_mean_height_of_prime_log_siegel_walfisz
#print axioms prime_block_mean_height_of_siegel_walfisz

end LambertDigits.PrimeInputs
