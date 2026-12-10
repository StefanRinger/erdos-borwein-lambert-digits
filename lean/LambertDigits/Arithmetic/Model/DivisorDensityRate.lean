import LambertDigits.Arithmetic.Model.DivisorDensityBasis.MultiplicationTableBounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded

/-! # The quantitative rate of the elementary divisor-density majorant

The imported Rankin majorant is put into the exact power form of the corresponding statement
using the unchanged Mertens theorem. The prefactor is a convergent real
sequence and is therefore bounded on all natural scales. No additional
analytic assumption is introduced.
-/

noncomputable section
open Filter Real
open scoped Topology
open PrimeGapNormality.Prime LambertDigits.Averages.Ordinary

namespace LambertDigits.Arithmetic.Model

/-- The concrete elementary Rankin majorant satisfies the literal rate
from Lemma for every D≥3 with a single positive constant.
-/
theorem rankinDensityMajorant_le_log_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 3 ≤ D →
      rankinDensityMajorant D ≤ C * (log D) ^ (-1 / 16 : ℝ) := by
  obtain ⟨b, hb⟩ := exists_tendsto_mertensPrimeReciprocalSum_sub_log_log
  let factor : ℕ → ℝ := fun D =>
    exp (3 * reciprocalSquareBudget) *
      exp (-(mertensPrimeReciprocalSum D - log (log D)) / 16) +
    2 * omegaMeanConstant *
      exp (15 * (mertensPrimeReciprocalSum D - log (log D)) / 16)
  have hfac1 := (hb.neg.div_const 16).rexp
  have hfac2 := ((hb.const_mul 15).div_const 16).rexp
  have hfactor : Tendsto factor atTop
      (𝓝 (exp (3 * reciprocalSquareBudget) * exp (-b / 16) +
        2 * omegaMeanConstant * exp (15 * b / 16))) :=
    (hfac1.const_mul (exp (3 * reciprocalSquareBudget))).add
      (hfac2.const_mul (2 * omegaMeanConstant))
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hfactor).exists_norm_le
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro D hD
  have hlog : 0 < log (D : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < D))
  have hCD : factor D ≤ max C 1 := by
    have habs : |factor D| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC _ ⟨D, rfl⟩
    exact (le_abs_self _).trans (habs.trans (le_max_left _ _))
  have hpow : (log (D : ℝ)) ^ (-1 / 16 : ℝ) = exp (-log (log D) / 16) := by
    rw [rpow_def_of_pos hlog]
    congr 1
    ring
  let S : ℝ := mertensPrimeReciprocalSum D
  let L : ℝ := log (log D)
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
  have heq : rankinDensityMajorant D = factor D * (log D) ^ (-1 / 16 : ℝ) := by
    rw [hpow]
    change exp (3 * reciprocalSquareBudget) * exp (-S / 16) +
      2 * omegaMeanConstant * exp (15 * S / 16) / log D =
      (exp (3 * reciprocalSquareBudget) * exp (-(S - L) / 16) +
        2 * omegaMeanConstant * exp (15 * (S - L) / 16)) * exp (-L / 16)
    rw [hfirst, show 2 * omegaMeanConstant * exp (15 * S / 16) / log D =
      2 * omegaMeanConstant * (exp (15 * S / 16) / log D) by ring, hsecond]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hCD (rpow_nonneg hlog.le _)

#print axioms rankinDensityMajorant_le_log_rpow

end LambertDigits.Arithmetic.Model
