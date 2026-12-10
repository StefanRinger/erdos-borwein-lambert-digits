/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ComplexPaperTrace

/-! # An absolute moment constant, fixed before the harmonic block width -/
noncomputable section
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical
namespace LambertDigits.Correlation.Construction.ComplexGraph

/-- Paper: as:graph (Lemma E.9), one absolute choice of the graph-moment base. -/
def absoluteGraphConstant : ℝ := 8 * Real.exp 150

/-- Paper: as:graph (Lemma E.9), the chosen absolute base is positive. -/
theorem absoluteGraphConstant_pos : 0 < absoluteGraphConstant := by
  exact mul_pos (by norm_num) (Real.exp_pos _)

/-- Paper: as:graph (Lemma E.9), the larger absolute base absorbs both finite comparison losses. -/
theorem power_absorbs_comparison {a b : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (hb : 4 * a ≤ b) (hn : n ≠ 0) :
    2 * (a ^ n + 1) ≤ b ^ n := by
  have han : 1 ≤ a ^ n := one_le_pow₀ ha
  have hfour : (4 : ℝ) ≤ 4 ^ n := le_self_pow₀ (by norm_num) hn
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * a) hb n
  rw [mul_pow] at hp
  nlinarith [mul_le_mul_of_nonneg_right hfour (pow_nonneg (by linarith : 0 ≤ a) n)]

/-- Paper: as:graph (Lemma E.9), the exact trace base with `C₂` absorbs `+1` and interval filling. -/
theorem graphMoment_absorbs_errors (W L : ℝ) (J k : ℕ)
    (hW : 1 ≤ W) (hJ : 1 ≤ J) (hk : 1 ≤ k) :
    2 * ((Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) + 1) ≤
      (Real.exp (4 * J) * (absoluteGraphConstant * Real.sqrt W) ^ J) ^ (2 * k) := by
  have hs : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have he : 1 ≤ Real.exp (150 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
  have hK : 1 ≤ Real.exp (4 * J : ℝ) := Real.one_le_exp_iff.mpr (by positivity)
  have hz : 1 ≤ 2 * Real.exp 150 * Real.sqrt W := by nlinarith
  have hzJ : 1 ≤ (2 * Real.exp 150 * Real.sqrt W) ^ J := one_le_pow₀ hz
  have ha : 1 ≤ Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J := by nlinarith
  apply power_absorbs_comparison ha ?_ (by omega)
  have hf : (4 : ℝ) ≤ 4 ^ J := le_self_pow₀ (by norm_num) (by omega)
  have hbase : absoluteGraphConstant * Real.sqrt W =
      4 * (2 * Real.exp 150 * Real.sqrt W) := by unfold absoluteGraphConstant; ring
  calc
    _ ≤ Real.exp (4 * J) * (4 ^ J * (2 * Real.exp 150 * Real.sqrt W) ^ J) := by
      nlinarith [mul_le_mul_of_nonneg_right hf
        (show 0 ≤ Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J by positivity)]
    _ = _ := by simp only [hbase, mul_pow]

#check @absoluteGraphConstant
#print axioms absoluteGraphConstant
#check @absoluteGraphConstant_pos
#print axioms absoluteGraphConstant_pos
#check @power_absorbs_comparison
#print axioms power_absorbs_comparison
#check @graphMoment_absorbs_errors
#print axioms graphMoment_absorbs_errors
end LambertDigits.Correlation.Construction.ComplexGraph
