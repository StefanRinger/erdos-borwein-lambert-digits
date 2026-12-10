import LambertDigits.Arithmetic.Model.DivisorDensityBasis.MultiplicationTableMean

/-!
# Product and asymptotic bounds for the multiplication-table argument

The two Rankin products are bounded in terms of the exact reciprocal-prime
mass. The final majorant tends to zero even after multiplication by log log D,
using only the already proved Mertens-II limit and elementary exponential decay.
-/

open Finset Filter Real
open scoped Topology
open PrimeGapNormality.Prime

namespace LambertDigits.Averages.Ordinary

noncomputable section

/-- The Euler product in the upper Rankin estimate with parameter 3/2. -/
def upperRankinProduct (D : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE, (1 + 1 / (2 * (p : ℝ) - 3))

/-- The exact squarefree-period mean used in the lower Rankin estimate. -/
def lowerRankinProduct (D : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE, (1 - 1 / (4 * (p : ℝ)))

/-- Reciprocal-prime mass is nonnegative at every cutoff. -/
theorem rankin_prime_mass_nonneg (D : ℕ) : 0 ≤ mertensPrimeReciprocalSum D := by
  unfold mertensPrimeReciprocalSum
  exact sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)

/-- Prime reciprocal squares are bounded by the fixed convergent square budget. -/
theorem sum_prime_inv_sq_le_reciprocalSquareBudget (D : ℕ) :
    (∑ p ∈ D.primesLE, ((p : ℝ) ^ 2)⁻¹) ≤ reciprocalSquareBudget := by
  exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).sum_le_tsum
    D.primesLE (fun _ _ => inv_nonneg.mpr (sq_nonneg _))

/-- Both Rankin factors are strictly positive, including the empty product. -/
theorem upperRankinProduct_pos (D : ℕ) : 0 < upperRankinProduct D := by
  unfold upperRankinProduct
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have hden : 0 < 2 * (p : ℝ) - 3 := by linarith
  positivity

/-- The squarefree-period Rankin product is strictly positive. -/
theorem lowerRankinProduct_pos (D : ℕ) : 0 < lowerRankinProduct D := by
  unfold lowerRankinProduct
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have hden : 0 < 4 * (p : ℝ) := by linarith
  have hlt : (1 : ℝ) / (4 * p) < 1 := (div_lt_one hden).mpr (by linarith)
  linarith

/-- The upper Rankin product costs half the reciprocal-prime mass and an
absolute convergent error. -/
theorem upperRankinProduct_le_exp (D : ℕ) :
    upperRankinProduct D ≤
      exp (mertensPrimeReciprocalSum D / 2 + 3 * reciprocalSquareBudget) := by
  have hlocal : ∀ p ∈ D.primesLE,
      log (1 + 1 / (2 * (p : ℝ) - 3)) ≤
        (1 / 2 : ℝ) * (p : ℝ)⁻¹ + 3 * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hden : 0 < 2 * (p : ℝ) - 3 := by linarith
    have hsplit : 1 / (2 * (p : ℝ) - 3) =
        (1 / 2 : ℝ) * (p : ℝ)⁻¹ + 3 / (2 * p * (2 * p - 3)) := by
      field_simp
      ring
    have hdenle : (p : ℝ) ^ 2 ≤ 2 * p * (2 * p - 3) := by
      nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp2)]
    have hrem : (3 : ℝ) / (2 * p * (2 * p - 3)) ≤ 3 / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenle
    calc
      log (1 + 1 / (2 * (p : ℝ) - 3)) ≤
          (1 + 1 / (2 * (p : ℝ) - 3)) - 1 :=
        log_le_sub_one_of_pos (by positivity)
      _ = 1 / (2 * (p : ℝ) - 3) := by ring
      _ ≤ (1 / 2 : ℝ) * (p : ℝ)⁻¹ + 3 * ((p : ℝ) ^ 2)⁻¹ := by
        rw [hsplit]
        simpa only [div_eq_mul_inv] using
          add_le_add (le_refl ((1 / 2 : ℝ) * (p : ℝ)⁻¹)) hrem
  apply le_exp_of_log_le
  calc
    log (upperRankinProduct D) =
        ∑ p ∈ D.primesLE, log (1 + 1 / (2 * (p : ℝ) - 3)) := by
      rw [upperRankinProduct, log_prod]
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have hden : 0 < 2 * (p : ℝ) - 3 := by linarith
      exact ne_of_gt (by positivity)
    _ ≤ mertensPrimeReciprocalSum D / 2 + 3 * reciprocalSquareBudget := by
      refine (sum_le_sum hlocal).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mertensPrimeReciprocalSum]
      have hsq := sum_prime_inv_sq_le_reciprocalSquareBudget D
      linarith

/-- The exact period mean gives an exponential saving of one quarter of
the reciprocal-prime mass. -/
theorem lowerRankinProduct_le_exp (D : ℕ) :
    lowerRankinProduct D ≤ exp (-mertensPrimeReciprocalSum D / 4) := by
  have hpos : ∀ p ∈ D.primesLE, 0 < 1 - 1 / (4 * (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hden : 0 < 4 * (p : ℝ) := by linarith
    have hlt : (1 : ℝ) / (4 * p) < 1 := (div_lt_one hden).mpr (by linarith)
    linarith
  have hlocal : ∀ p ∈ D.primesLE,
      log (1 - 1 / (4 * (p : ℝ))) ≤ -(1 / 4 : ℝ) * (p : ℝ)⁻¹ := by
    intro p hp
    calc
      log (1 - 1 / (4 * (p : ℝ))) ≤ (1 - 1 / (4 * (p : ℝ))) - 1 :=
        log_le_sub_one_of_pos (hpos p hp)
      _ = -(1 / 4 : ℝ) * (p : ℝ)⁻¹ := by ring
  apply le_exp_of_log_le
  calc
    log (lowerRankinProduct D) = ∑ p ∈ D.primesLE, log (1 - 1 / (4 * (p : ℝ))) := by
      rw [lowerRankinProduct, log_prod]
      exact fun p hp => (hpos p hp).ne'
    _ ≤ ∑ p ∈ D.primesLE, -(1 / 4 : ℝ) * (p : ℝ)⁻¹ := sum_le_sum hlocal
    _ = -mertensPrimeReciprocalSum D / 4 := by
      rw [← mul_sum, mertensPrimeReciprocalSum]
      ring

/-- A rational lower bound sufficient for the upper Rankin exponent. -/
theorem two_fifths_le_log_three_halves : (2 / 5 : ℝ) ≤ log (3 / 2 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 1
  norm_num at h
  linarith

/-- A rational upper bound sufficient for the lower Rankin exponent. -/
theorem log_four_thirds_le_seven_twentyfourths : log (4 / 3 : ℝ) ≤ (7 / 24 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 1
  norm_num at h
  linarith

/-- The density majorant obtained by combining the two Rankin estimates. -/
def rankinDensityMajorant (D : ℕ) : ℝ :=
  exp (3 * reciprocalSquareBudget) * exp (-mertensPrimeReciprocalSum D / 16) +
    2 * omegaMeanConstant * exp (15 * mertensPrimeReciprocalSum D / 16) / log D

/-- The majorant is positive once the logarithmic denominator is positive. -/
theorem rankinDensityMajorant_pos {D : ℕ} (hD : 2 ≤ D) :
    0 < rankinDensityMajorant D := by
  have hlog : 0 < log (D : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < D))
  have hC := omegaMeanConstant_pos
  unfold rankinDensityMajorant
  positivity

/-- The Rankin majorant vanishes even after paying the log-log entropy cost. -/
theorem tendsto_rankinDensityMajorant_mul_loglog :
    Tendsto (fun D : ℕ => rankinDensityMajorant D * log (log D)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_tendsto_mertensPrimeReciprocalSum_sub_log_log
  have hL : Tendsto (fun D : ℕ => log (log D)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdecay :
      Tendsto (fun D : ℕ => log (log D) * exp (-log (log D) / 16))
        atTop (𝓝 0) := by
    have hp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (1 : ℝ) (1 / 16 : ℝ) (by norm_num)
    refine (hp.comp hL).congr' (Eventually.of_forall fun D => ?_)
    simp only [Function.comp_def, rpow_one]
    congr 1
    congr 1
    ring
  have hfac1 := (hb.neg.div_const 16).rexp
  have hfac2 := ((hb.const_mul 15).div_const 16).rexp
  have hfactor := (hfac1.const_mul (exp (3 * reciprocalSquareBudget))).add
    (hfac2.const_mul (2 * omegaMeanConstant))
  have hlim := hfactor.mul hdecay
  simp only [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with D hD
  let S : ℝ := mertensPrimeReciprocalSum D
  let L : ℝ := log (log D)
  have hlog : 0 < log (D : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < D))
  have hexp : exp L = log (D : ℝ) := exp_log hlog
  have hfirst : exp (-S / 16) = exp (-(S - L) / 16) * exp (-L / 16) := by
    rw [← exp_add]
    congr 1
    ring
  have hsecond : exp (15 * S / 16) / log D =
      exp (15 * (S - L) / 16) * exp (-L / 16) := by
    rw [← hexp, ← exp_sub, ← exp_add]
    congr 1
    ring
  change
    (exp (3 * reciprocalSquareBudget) * exp (-(S - L) / 16) +
      2 * omegaMeanConstant * exp (15 * (S - L) / 16)) * (L * exp (-L / 16)) =
    (exp (3 * reciprocalSquareBudget) * exp (-S / 16) +
      2 * omegaMeanConstant * exp (15 * S / 16) / log D) * L
  rw [hfirst, show 2 * omegaMeanConstant * exp (15 * S / 16) / log D =
    2 * omegaMeanConstant * (exp (15 * S / 16) / log D) by ring, hsecond]
  ring

end

end LambertDigits.Averages.Ordinary
