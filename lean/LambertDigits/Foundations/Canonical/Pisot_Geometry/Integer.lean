import LambertDigits.Pisot.Geometry.GreedyFoundations
import LambertDigits.Pisot.Geometry.ParryInteger
import LambertDigits.Foundations.Canonical.Pisot_Geometry.WordCylinder
import LambertDigits.Pisot.Geometry.Prefix
import LambertDigits.Digits.Laws.NormalReflection

/-!
# Exact agreement with the project's integer-base normality

This proof compares actual digit words and their actual Parry cylinders.
The finite prefix and the absolute-value convention are both accounted for.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Geometry

theorem greedyWord_natCast (B : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (r n : ℕ) :
    greedyWord (B : ℝ) x r n = integerWord B x r n := by
  funext i
  exact greedyDigit_natCast B hx (n + i)

theorem greedyCylinder_natCast (B r : ℕ) (w : Fin r → ℕ) :
    greedyCylinder (B : ℝ) r w = integerCylinder B r w := by
  ext x
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · simp only [greedyCylinder, integerCylinder, Set.mem_setOf_eq, hx, true_and,
      greedyWord_natCast B hx r 0]
  · simp only [greedyCylinder, integerCylinder, Set.mem_setOf_eq, hx, false_and]

/-- The Parry probability of every actual integer-base word, including
inadmissible words and the empty word. -/
theorem parryMeasure_greedyCylinder_natCast {B : ℕ} (hB : 0 < B)
    (r : ℕ) (w : Fin r → ℕ) :
    (parryMeasure (B : ℝ)).real (greedyCylinder (B : ℝ) r w) =
      if ∀ i, w i < B then 1 / (B : ℝ) ^ r else 0 := by
  classical
  rw [greedyCylinder_natCast, parryMeasure_natCast]
  have hsub : integerCylinder B r w ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ hx => hx.1
  calc
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real (integerCylinder B r w) =
        volume.real (integerCylinder B r w) :=
      congrArg ENNReal.toReal (Measure.restrict_eq_self volume hsub)
    _ = if ∀ i, w i < B then 1 / (B : ℝ) ^ r else 0 := by
      by_cases hw : ∀ i, w i < B
      · obtain ⟨d, hd, rfl⟩ := exists_integerCodeWord hB w hw
        rw [if_pos (integerCodeWord_lt hB r d), integerCylinder_codeWord hB hd]
        have hp : (0 : ℝ) < (B : ℝ) ^ r :=
          pow_pos (by exact_mod_cast hB) r
        rw [Real.volume_real_Ico_of_le (by
          apply div_le_div_of_nonneg_right _ hp.le
          linarith)]
        ring
      · rw [if_neg hw, integerCylinder_eq_empty hB hw]
        simp

theorem greedyGeneric_natCast_iff {B : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    GreedyGeneric (B : ℝ) x ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x := by
  rw [isNormal_iff_integerWordFrequency hB x]
  unfold GreedyGeneric
  apply forall_congr'
  intro r
  apply forall_congr'
  intro w
  rw [parryMeasure_greedyCylinder_natCast hB]
  have hf : greedyFrequency (B : ℝ) x r w = fun N : ℕ =>
      (((Finset.range N).filter (fun n => integerWord B x r n = w)).card : ℝ) /
        (N : ℝ) := by
    funext N
    simp only [greedyFrequency, greedyWord_natCast B hx]
  rw [hf]

/-- The paper's full greedy Parry normality agrees exactly with the normality
predicate used throughout the project for every integer base at least two. -/
theorem isBetaNormal_natCast_iff (B : ℕ) (hB : 2 ≤ B) (t : ℝ) :
    IsBetaNormal (B : ℝ) t ↔ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B t := by
  have hB0 : 0 < B := lt_of_lt_of_le (by decide : 0 < 2) hB
  have hB1 : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  rw [IsBetaNormal, and_iff_right hB1,
    greedyGeneric_natCast_iff hB0 (normalizedValue_mem_Ico hB1 t)]
  unfold normalizedValue
  exact (isNormal_div_pow_iff hB0 (normalizationExponent (B : ℝ) t) |t|).trans
    (LambertDigits.Digits.Laws.isNormal_abs_iff hB t)

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.parryMeasure_greedyCylinder_natCast
#print axioms LambertDigits.Pisot.Geometry.greedyGeneric_natCast_iff
#print axioms LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff
