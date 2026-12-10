import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.PrimeInputs.PrimeSmallHeight

/-!
# The three cases by character and height give paper (3.58)

The remaining analytic block bounds are visible inputs. The
principal-character case at small height is established entirely
elementarily. All constants precede A; only the common threshold
for λ^A < (log X)^(1/125) depends on A.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- Every fixed real power of λ eventually lies below the modulus bound.
This is the only size threshold depending on A. -/
theorem eventually_lambda_rpow_le_modulus_bound (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, (LambertDigits.Collision.lambda X) ^ A ≤ modulusBound X := by
  have hlim := (tendsto_exp_mul_div_rpow_atTop A (1 / 125)
    (by norm_num : (0 : ℝ) < 1 / 125)).comp lambda_tendsto
  filter_upwards [hlim.eventually_ge_atTop 1,
    lambda_tendsto.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)] with X hh hl hX
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hl A)).mp hh
  rw [modulusBound, log_rpow_eq_exp_lambda hX]
  simpa only [one_mul] using h

/-- The three blocks begin above the modulus bound, so the
principal-character values on their primes are actually one. -/
theorem modulus_bound_le_mean_lower_bound {X : ℝ} (hX : 1 < X)
    (hlog : 1 ≤ Real.log X) : modulusBound X ≤ meanLowerBound X := by
  have hl : 0 ≤ LambertDigits.Collision.lambda X := Real.log_nonneg hlog
  exact (modulus_bound_le_small_upper_bound hX hl).trans
    (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)))

theorem modulus_bound_le_block_lower_bound {X : ℝ} (hX : 1 < X)
    (hlog : 1 ≤ Real.log X) : modulusBound X ≤ blockLowerBound X := by
  exact (modulus_bound_le_mean_lower_bound hX hlog).trans
    (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)))

/-- Complete uniform case distinction for the infimum in (3.58).
The new elementary work is established; the three analytic block-sum
contracts remain transparent in the theorem statement. -/
theorem prime_distance_of_blocks
    (hklein : primeBlockSmallHeight) (hgross : primeBlockLargeHeight)
    (hmittel : primeBlockMeanHeight) : primeDistance := by
  obtain ⟨Ck, Xk, hCk, _, hk⟩ := hklein
  obtain ⟨Cg, Xg, hCg, _, hgr⟩ := hgross
  obtain ⟨Cm, Xm, hCm, _, hm⟩ := hmittel
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro A _hA
  have hevent : ∀ᶠ X : ℝ in atTop, ∀ (g : ℕ → ℂ) (θ : ℝ),
      primeValueHypothesis A X g θ →
        (1 / 16 : ℝ) * Real.sqrt (LambertDigits.Collision.lambda X) ≤
          M g (X ^ (2 : ℕ)) (modulusBound X) := by
    filter_upwards [eventually_ge_atTop Xk, eventually_ge_atTop Xg,
      eventually_ge_atTop Xm, eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      lambda_tendsto.eventually_ge_atTop 1,
      lambda_tendsto.eventually_ge_atTop (16 * Ck),
      lambda_tendsto.eventually_ge_atTop (16 * Cg),
      lambda_tendsto.eventually_ge_atTop (16 * Cm),
      eventually_lambda_rpow_le_modulus_bound A,
      eventually_block_primeWindow_lower,
      eventually_mean_prime_window_lower,
      eventually_small_prime_window_lower,
      eventually_small_phase_error] with X hXk hXg hXm hX hlog hl hCkX hCgX hCmX
        hAQ hmassB hmassM hmassK herr
    intro g θ hg
    have hXpos : 0 < X := zero_lt_one.trans hX
    have hlpos : 0 < LambertDigits.Collision.lambda X := zero_lt_one.trans_le hl
    have hsqrt : Real.sqrt (LambertDigits.Collision.lambda X) ≤ LambertDigits.Collision.lambda X :=
      Real.sqrt_le_self_iff.mpr (Or.inr hl)
    have hQ : 1 ≤ modulusBound X :=
      Real.one_le_rpow hlog (by norm_num)
    have hXX : X ≤ X ^ (2 : ℕ) := by nlinarith
    have hQB := modulus_bound_le_block_lower_bound hX hlog
    have hQM := modulus_bound_le_mean_lower_bound hX hlog
    have hupper : smallUpperBound X ≤ X ^ (2 : ℕ) :=
      (exp_log_rpow_le_self hXpos hlog (by norm_num)).trans hXX
    have hblockprime : ∀ p : ℕ, p.Prime → blockLowerBound X < (p : ℝ) →
        (p : ℝ) ≤ X → g p = LambertDigits.Collision.ePhase θ := by
      intro p hp hlo hup
      exact hg.2.1 p hp ((hAQ.trans hQB).trans_lt hlo) (hup.trans hXX)
    have hmittelprime : ∀ p : ℕ, p.Prime → meanLowerBound X < (p : ℝ) →
        (p : ℝ) ≤ X ^ (2 : ℕ) → g p = LambertDigits.Collision.ePhase θ := by
      intro p hp hlo hup
      exact hg.2.1 p hp ((hAQ.trans hQM).trans_lt hlo) hup
    apply le_M (sq_nonneg X) hQ
    intro q hq hqQ χ t ht
    by_cases hheight : 10 * LambertDigits.Collision.lambda X ≤ |t|
    · have hbound := hgr X hXg q hq hqQ χ t hheight ht
      have hd := prime_window_sub_block_norm_le_distance_square hg.1.1 χ t θ
        (blockLowerBound X) X (X ^ (2 : ℕ)) hXX hblockprime
      linarith
    · have hheight' : |t| < 10 * LambertDigits.Collision.lambda X := lt_of_not_ge hheight
      by_cases hprincipal : χ = 1
      · subst χ
        by_cases hlow : |t| < (Real.log X) ^ (-1 / 2 : ℝ)
        · have hd := principal_small_distance_lower hg hX hlpos hq hqQ hAQ hupper
            hmassK herr hlow.le
          have hs0 := Real.sqrt_nonneg (LambertDigits.Collision.lambda X)
          linarith
        · have hbound := hm X hXm q hq hqQ t (le_of_not_gt hlow) hheight'
          have hd := prime_window_sub_block_norm_le_distance_square hg.1.1
            (1 : DirichletCharacter ℂ q) t θ (meanLowerBound X) (X ^ (2 : ℕ))
              (X ^ (2 : ℕ)) le_rfl hmittelprime
          linarith
      · have hbound := hk X hXk q hq hqQ χ hprincipal t hheight'
        have hd := prime_window_sub_block_norm_le_distance_square hg.1.1 χ t θ
          (blockLowerBound X) X (X ^ (2 : ℕ)) hXX hblockprime
        linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hevent
  refine ⟨max (Real.exp (Real.exp 1)) X₀, le_max_left _ _, ?_⟩
  intro X hX g θ hg
  exact hX₀ X ((le_max_right _ _).trans hX) g θ hg

#print axioms prime_distance_of_blocks

end LambertDigits.PrimeInputs
