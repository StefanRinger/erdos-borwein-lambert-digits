import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithmic Dedekind zeta pole

The positive actual residue and the existing Mathlib limit give the
logarithmic error without an additional analytic input. The norm allows
a direct connection to Mathlib's complex-valued zeta function; the real
series adapter is given separately.
-/

noncomputable section
open Filter
open scoped Topology NumberField
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

theorem dedekindZeta_logNorm_pole :
    Tendsto (fun s : ℝ => Real.log ‖NumberField.dedekindZeta K s‖ + Real.log (s - 1))
      (𝓝[>] 1) (𝓝 (Real.log (NumberField.dedekindZeta_residue K))) := by
  have hres := NumberField.dedekindZeta_residue_pos K
  have hn : Tendsto
      (fun s : ℝ => ‖((s - 1 : ℝ) : ℂ) * NumberField.dedekindZeta K s‖)
      (𝓝[>] 1) (𝓝 (NumberField.dedekindZeta_residue K)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hres] using
      (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have hl := (Real.continuousAt_log hres.ne').tendsto.comp hn
  have hp := hn.eventually (eventually_gt_nhds hres)
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin, hp] with s hs hsp
  have hspos : 0 < s - 1 := sub_pos.mpr hs
  have hz : ‖NumberField.dedekindZeta K s‖ ≠ 0 := by
    intro hz
    rw [norm_mul, hz, mul_zero] at hsp
    exact lt_irrefl _ hsp
  simp only [Function.comp_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos,
    Real.log_mul hspos.ne' hz, add_comm]

theorem dedekindZeta_logNorm_pole_error_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      |Real.log ‖NumberField.dedekindZeta K s‖ - Real.log (1 / (s - 1))| ≤ C := by
  refine ⟨|Real.log (NumberField.dedekindZeta_residue K)| + 1, by positivity, ?_⟩
  have h := (dedekindZeta_logNorm_pole K).abs.eventually_le_const
    (lt_add_one |Real.log (NumberField.dedekindZeta_residue K)|)
  simpa only [one_div, Real.log_inv, sub_neg_eq_add] using h

#print axioms dedekindZeta_logNorm_pole
#print axioms dedekindZeta_logNorm_pole_error_bounded

end LambertDigits.Applications.Classical
