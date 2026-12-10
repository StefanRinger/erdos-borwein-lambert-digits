import LambertDigits.Foundations.Canonical.Foundations_Entropy.NormalityDefinitions
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel
import LambertDigits.Probability.BudgetBasis
/-! # Entropy in bits and the actual normality criterion

Paper: Appendix, Lemmas. The laws concern the actual
floor/fract words of the real number, not an arithmetic replacement model.
-/

noncomputable section
open Finset Real Filter
open scoped Topology

namespace LambertDigits.Foundations.Entropy

/-- Word entropy in bits on the actual sample `(Y,2Y]`. -/
def wordEntropy (B r : ℕ) (x Y : ℝ) : ℝ :=
  LambertDigits.Averages.blockEntropy B r (LambertDigits.Averages.dyadicFreq B r x Y)

/-- The deficit, for fixed `r ≥ 1` and `B ≥ 2`.
-/
def wordDeficit (B r : ℕ) (x Y : ℝ) : ℝ :=
  1 - wordEntropy B r x Y / ((r : ℝ) * logb 2 B)

/-- Unit conversion is a theorem: entropy in nats equals entropy
in bits multiplied by the natural logarithm `log 2`. -/
theorem entropy_bit_mul_log_two {α : Type*} [Fintype α] (p : α → ℝ) :
    LambertDigits.Averages.finiteEntropy p * log 2 = LambertDigits.Probability.entropy p := by
  unfold LambertDigits.Averages.finiteEntropy
  rw [div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  simp only [LambertDigits.Probability.entropy, negMulLog, neg_mul, sum_neg_distrib]

theorem word_capacity_pos {B r : ℕ} (hB : 2 ≤ B) (hr : 1 ≤ r) :
    0 < (r : ℝ) * logb 2 B := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  exact mul_pos hr' (div_pos (log_pos hb) (log_pos one_lt_two))

/-- Lemma: the actual digit sequence is normal exactly when the
deficit vanishes for every fixed word length, along all real scales.
-/
theorem lem_deficit {B : ℕ} (hB : 2 ≤ B) (x : ℝ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x ↔
      ∀ r : ℕ, 1 ≤ r →
        Tendsto (fun Y : ℝ => wordDeficit B r x Y) atTop (𝓝 0) := by
  rw [is_normal_iff_preparation (by omega : 0 < B) x,
    LambertDigits.Averages.isNormal_iff_dyadicEntropy hB x]
  constructor
  · intro h r hr
    have hc := word_capacity_pos hB hr
    have ht := (h r hr).div_const ((r : ℝ) * logb 2 B)
    have hs := (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub ht
    simpa only [wordDeficit, wordEntropy, div_self hc.ne', sub_self] using hs
  · intro h r hr
    have hc := word_capacity_pos hB hr
    have hs := ((tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub (h r hr)).mul_const
        ((r : ℝ) * logb 2 B)
    have he (Y : ℝ) :
        (1 - wordDeficit B r x Y) * ((r : ℝ) * logb 2 B) =
          wordEntropy B r x Y := by
      unfold wordDeficit
      rw [sub_sub_cancel, div_mul_cancel₀ _ hc.ne']
    simpa only [sub_zero, one_mul, he, wordEntropy] using hs

/-- The deficits of nonempty actual words are nonnegative. -/
theorem word_deficit_nonneg {B r : ℕ} (hB : 2 ≤ B) (hr : 1 ≤ r)
    (x Y : ℝ) (hY : 1 ≤ Y) : 0 ≤ wordDeficit B r x Y := by
  have hc := word_capacity_pos hB hr
  have hh := LambertDigits.Averages.blockEntropy_dyadicFreq_le
    (by omega : 0 < B) r x Y hY
  exact sub_nonneg.mpr ((div_le_one hc).mpr hh)

/-- Lemma(E1) on every finite weighted sample.
The bound retains the paper's constant `+3` in bits.
-/
theorem entropy_E1_finite {ι : Type*} (S : LambertDigits.Averages.Sample ι)
    (V : ι → ℤ) (c : ℤ) {m : ℝ}
    (hm : S.mean (fun i => |(V i : ℝ) - (c : ℝ)|) ≤ m) :
    S.H V ≤ logb 2 (1 + m) + 3 := by
  have hmu : 0 ≤ S.mean (fun i => |(V i : ℝ) - (c : ℝ)|) :=
    S.mean_nonneg _ (fun _ _ => abs_nonneg _)
  have hm0 : 0 ≤ m := hmu.trans hm
  have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by
    have hh := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hlog2pos : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hmeanlog : log (1 + S.mean (fun i => |(V i : ℝ) - (c : ℝ)|)) ≤
      log (1 + m) := log_le_log (by positivity) (add_le_add (le_refl 1) hm)
  calc S.H V ≤ 1 + LambertDigits.Averages.geometricEntropy
        (S.mean (fun i => |(V i : ℝ) - (c : ℝ)|)) := S.H_int_le_geometric V c
    _ ≤ 1 + (log (1 + S.mean (fun i => |(V i : ℝ) - (c : ℝ)|)) + 1) /
        log 2 := add_le_add (le_refl 1)
          (LambertDigits.Averages.geometricEntropy_le_log hmu)
    _ ≤ 1 + (log (1 + m) + 1) / log 2 := by
      exact add_le_add (le_refl 1)
        (div_le_div_of_nonneg_right (add_le_add hmeanlog (le_refl 1)) hlog2pos.le)
    _ ≤ logb 2 (1 + m) + 3 := by
      rw [logb, add_div]
      have hi : (1 : ℝ) / log 2 ≤ 2 := (div_le_iff₀ hlog2pos).mpr (by linarith)
      linarith

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.entropy_bit_mul_log_two
#print axioms LambertDigits.Foundations.Entropy.entropy_bit_mul_log_two
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.lem_deficit
#print axioms LambertDigits.Foundations.Entropy.lem_deficit
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.entropy_E1_finite
#print axioms LambertDigits.Foundations.Entropy.entropy_E1_finite
