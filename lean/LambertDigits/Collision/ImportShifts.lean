import LambertDigits.Collision.ImportFidelity
import LambertDigits.Collision.FrequencyRates

/-! # Totalization in the literal imported statement is eventually invisible

Paper 2095–2109. Sources are eventually positive even for all allowed
negative shifts. Hence extension by zero to nonpositive integers adds
no mathematical convention to Proposition.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace LambertDigits.Collision

theorem eventually_importRange_lt_sqrt (a : ℝ) :
    ∀ᶠ X : ℝ in atTop, Real.exp (a * Real.sqrt (lambda X)) < Real.sqrt X := by
  have ht : Tendsto (fun X => lambda X / Real.log X) atTop (𝓝 0) := by
    simpa only [lambda, Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hc : Tendsto (fun X => (|a| + 1) * (lambda X / Real.log X)) atTop (𝓝 0) := by
    simpa using ht.const_mul (|a| + 1)
  filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    lambda_tendsto.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with X hsmall hl hX
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hs : Real.sqrt (lambda X) ≤ lambda X :=
    Real.sqrt_le_self_iff.mpr (Or.inr hl)
  have hm : (|a| + 1) * lambda X < Real.log X / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hlog] at hsmall
    linarith
  have hb : a * Real.sqrt (lambda X) < Real.log X / 2 := by
    calc
      _ ≤ |a| * Real.sqrt (lambda X) :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (Real.sqrt_nonneg _)
      _ ≤ |a| * lambda X := mul_le_mul_of_nonneg_left hs (abs_nonneg a)
      _ ≤ (|a| + 1) * lambda X := by nlinarith
      _ < _ := hm
  have hX0 : 0 < X := lt_trans zero_lt_one hX
  rw [← Real.log_sqrt hX0.le] at hb
  exact (Real.exp_lt_exp.mpr hb).trans_eq (Real.exp_log (Real.sqrt_pos.mpr hX0))

/-- Uniformly over the entire shift window, not only the nonnegative
shifts 0,b actually needed later. -/
theorem eventually_import_sources_positive (a : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, Real.sqrt X ≤ u →
      ∀ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, ∀ h : ℤ,
        |(h : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) → 0 < (n : ℤ) + h := by
  filter_upwards [eventually_importRange_lt_sqrt a] with X hX
  intro u hu n hn h hh
  have hu0 : 0 ≤ u := (Real.sqrt_nonneg X).trans hu
  have hnreal := (mem_source_interval_iff hu0 n).mp hn
  have hlo := (abs_le.mp hh).1
  have hreal : (0 : ℝ) < (n : ℝ) + (h : ℝ) := by linarith
  exact_mod_cast hreal

#print axioms eventually_import_sources_positive

end LambertDigits.Collision
