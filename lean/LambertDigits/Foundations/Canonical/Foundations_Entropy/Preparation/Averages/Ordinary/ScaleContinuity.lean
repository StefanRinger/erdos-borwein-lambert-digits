import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.NaturalDyadic

/-!
# Continuity of dyadic word laws in the scale

Moving the scale by a small relative amount changes each atom probability by
a universal multiple of that amount. The bound below uses the existing
interval comparison and the constant 14; no property of the digit sequence
or of an arithmetic function is assumed.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- Every dyadic word probability belongs to the unit interval. -/
theorem dyadicFreq_mem_Icc (B r : ℕ) (α Y : ℝ) (hY : 1 ≤ Y) (v : ℕ) :
    dyadicFreq B r α Y v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← dyadicSample_law_wordCode B r α Y hY v]
  exact ⟨(dyadicSample Y hY).law_nonneg _ _,
    (dyadicSample Y hY).law_le_one _ _⟩

/-- Relative scale continuity, uniformly in the observed word and real number.
-/
theorem abs_dyadicFreq_sub_le_of_close_scale (B r : ℕ) (α : ℝ)
    {θ Y Y' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hY : 4 / θ ≤ Y)
    (hYY' : Y ≤ Y') (hY' : Y' ≤ (1 + θ) * Y) (v : ℕ) :
    |dyadicFreq B r α Y v - dyadicFreq B r α Y' v| ≤ 14 * θ := by
  have hY0 : 0 ≤ Y := (div_nonneg (by norm_num) hθ.le).trans hY
  have hθY : 4 ≤ θ * Y := by
    have h := (div_le_iff₀ hθ).mp hY
    nlinarith
  have hY2 : 2 ≤ Y := by
    have h := mul_le_mul_of_nonneg_right hθ1 hY0
    nlinarith
  have hY'2 : 2 ≤ Y' := hY2.trans hYY'
  have hlo : ⌊Y⌋ + 1 ≤ ⌊Y'⌋ + 1 := by
    have h := Int.floor_mono hYY'
    omega
  have hhi : ⌊2 * Y⌋ + 1 ≤ ⌊2 * Y'⌋ + 1 := by
    have h := Int.floor_mono (show 2 * Y ≤ 2 * Y' by linarith)
    omega
  have hcomp := abs_intervalSample_law_sub_le
    (⌊Y'⌋ + 1) (⌊2 * Y'⌋ + 1) (⌊Y⌋ + 1) (⌊2 * Y⌋ + 1)
    (dyadicIntEndpoints_lt hY'2) (dyadicIntEndpoints_lt hY2) hlo hhi
    (fun n : ℤ => wordCode B r ((B : ℝ) ^ n.toNat * α)) v
  rw [← progressionSample_one_law_eq hY'2,
    ← progressionSample_one_law_eq hY2,
    progressionSample_one_wordCode_law r α Y' hY'2 v,
    progressionSample_one_wordCode_law r α Y hY2 v, abs_sub_comm] at hcomp
  have hE :
      (((⌊2 * Y'⌋ + 1 : ℤ) : ℝ) - (⌊2 * Y⌋ + 1 : ℤ)) +
        (((⌊Y'⌋ + 1 : ℤ) : ℝ) - (⌊Y⌋ + 1 : ℤ)) ≤ 3 * θ * Y + 2 := by
    push_cast
    nlinarith [Int.floor_le (2 * Y'), Int.lt_floor_add_one (2 * Y),
      Int.floor_le Y', Int.lt_floor_add_one Y]
  have hgap :
      Y / 2 ≤ ((⌊2 * Y'⌋ + 1 : ℤ) : ℝ) - (⌊Y'⌋ + 1 : ℤ) :=
    (by linarith : Y / 2 ≤ Y' / 2).trans (dyadicInt_length_lower hY'2)
  have hgap_pos :
      0 < ((⌊2 * Y'⌋ + 1 : ℤ) : ℝ) - (⌊Y'⌋ + 1 : ℤ) :=
    lt_of_lt_of_le (by linarith) hgap
  refine hcomp.trans ((div_le_iff₀ hgap_pos).mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left hgap hθ.le
  nlinarith

end LambertDigits.Averages
