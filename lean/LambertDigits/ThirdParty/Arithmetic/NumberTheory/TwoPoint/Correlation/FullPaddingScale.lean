/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeReciprocalTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Cost of a full internal padding supply

Halving the positive graph exponent absorbs this loss.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical Topology

lemma fullPadding_normalizer_le_exp_mass (Q : Finset ℕ) :
    paddingTiltNormalizer Q ≤ Real.exp (4 * ∑ p ∈ Q, (1 : ℝ) / p) := by
  rw [paddingTiltNormalizer,
    Finset.prod_coe_sort Q (fun p : ℕ => 1 + 4 / (p : ℝ))]
  have hp := Real.prod_one_add_le_exp_sum Q
    (f := fun p : ℕ => 4 / (p : ℝ)) (fun _ => by positivity)
  convert hp using 1
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Only the removed small primes cost mass. The constant factor
is absolute and is chosen before the variable set Q. -/
theorem fullPadding_small_normalizer_polylog :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 2 ≤ L →
      ∀ Q : Finset ℕ, Q ⊆ sievePrimesUpTo L →
        paddingTiltNormalizer Q ≤ B * (Real.log L) ^ (4 : ℕ) := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  refine ⟨Real.exp (4 * C), Real.exp_pos _, ?_⟩
  intro L hL Q hQ
  have hmass : (∑ p ∈ Q, (1 : ℝ) / p) ≤ Real.log (Real.log L) + C := by
    have hs : (∑ p ∈ Q, (1 : ℝ) / p) ≤
        ∑ p ∈ sievePrimesUpTo L, (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
    have he := (abs_le.mp (hC L hL)).2
    linarith
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  calc
    paddingTiltNormalizer Q ≤ Real.exp (4 * ∑ p ∈ Q, (1 : ℝ) / p) :=
      fullPadding_normalizer_le_exp_mass Q
    _ ≤ Real.exp (4 * (Real.log (Real.log L) + C)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (4 * C) * (Real.log L) ^ (4 : ℕ) := by
      rw [show 4 * (Real.log (Real.log L) + C) =
        4 * C + (4 : ℕ) * Real.log (Real.log L) by push_cast; ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hlog]

theorem fullPadding_normalizer_ratio_polylog :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 2 ≤ L →
      ∀ Qsmall Qfull : Finset ℕ, Qsmall ⊆ Qfull →
        Qfull \ Qsmall ⊆ sievePrimesUpTo L →
        paddingTiltNormalizer Qfull / paddingTiltNormalizer Qsmall ≤
          B * (Real.log L) ^ (4 : ℕ) := by
  obtain ⟨B, hB, hsmall⟩ := fullPadding_small_normalizer_polylog
  refine ⟨B, hB, ?_⟩
  intro L hL Qsmall Qfull hQ hremoved
  rw [fullPadding_normalizer_ratio Qsmall Qfull hQ]
  exact hsmall L hL _ hremoved

/-- Pure normalization step. Positivity of Sfull is needed because
total division at Sfull=0 would not express a numerator bound. -/
lemma fullPadding_graph_bound_transfer {z : ℂ} {Ssmall Sfull C R : ℝ}
    (hsmall : 0 < Ssmall) (hfull : 0 < Sfull) (hC : 0 ≤ C)
    (hgraph : ‖z‖ / Sfull ≤ C) (hratio : Sfull / Ssmall ≤ R) :
    ‖z‖ / Ssmall ≤ C * R := by
  calc
    ‖z‖ / Ssmall = (‖z‖ / Sfull) * (Sfull / Ssmall) := by
      field_simp [hfull.ne', hsmall.ne']
    _ ≤ C * R := mul_le_mul hgraph hratio
      (div_nonneg hfull.le hsmall.le) hC

/-- A fixed logarithmic normalization uses arbitrarily little
of a positive power exponent. -/
theorem fullPadding_polylog_le_power (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      B * (Real.log L) ^ (4 : ℕ) ≤ L ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (s := ε) hε).bound (show 0 < 1 / B by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L h hL
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, Real.rpow_ofNat,
    abs_of_nonneg (by positivity : 0 ≤ (Real.log L) ^ (4 : ℕ)),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at h
  have hm := mul_le_mul_of_nonneg_left h hB.le
  calc
    B * (Real.log L) ^ (4 : ℕ) ≤ B * ((1 / B) * L ^ ε) := hm
    _ = L ^ ε := by field_simp [hB.ne']

theorem fullPadding_polylog_saving (B τ : ℝ) (hB : 0 < B) (hτ : 0 < τ) :
    ∀ᶠ L : ℝ in atTop,
      B * (Real.log L) ^ (4 : ℕ) * L ^ (-τ) ≤ L ^ (-(τ / 2)) := by
  filter_upwards [fullPadding_polylog_le_power B (τ / 2) hB (by positivity),
    eventually_ge_atTop (1 : ℝ)] with L h hL
  have hLp : 0 < L := by linarith
  calc
    B * (Real.log L) ^ (4 : ℕ) * L ^ (-τ) ≤ L ^ (τ / 2) * L ^ (-τ) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hLp.le _)
    _ = L ^ (-(τ / 2)) := by
      rw [← Real.rpow_add hLp]
      congr 1
      ring

end LambertDigits.Correlation.Construction
