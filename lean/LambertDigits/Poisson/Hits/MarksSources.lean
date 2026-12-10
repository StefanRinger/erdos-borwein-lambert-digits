import LambertDigits.Poisson.Hits.MarksMoments
import LambertDigits.Poisson.Hits.MomentsMarks
import LambertDigits.Arithmetic.Model.ArrayParameter

/-! # The full source average weighted by the target before losses -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem sourceTargetWeight_nonneg (R : ℕ) (hR : 1 ≤ R) (u : ℕ) :
    0 ≤ sourceTargetWeight R u := by
  apply sum_nonneg
  intro γ _
  exact mul_nonneg (LambertDigits.Digits.Laws.elementaryMarkDensity_spec.nonneg R hR γ)
    (by split_ifs <;> norm_num)

theorem sourceTargetWeight_le_one (R : ℕ) (hR : 1 ≤ R) (u : ℕ) :
    sourceTargetWeight R u ≤ 1 := by
  rw [← LambertDigits.Digits.Laws.elementaryMarkDensity_spec.sum_eq_one R hR]
  apply sum_le_sum
  intro γ _
  exact mul_le_of_le_one_right (LambertDigits.Digits.Laws.elementaryMarkDensity_spec.nonneg R hR γ)
    (by split_ifs <;> norm_num)

/-- The original word-source incidences, including every incidence later
deleted and every initial class later discarded. -/
def fullSources (Y η : ℝ) : Finset (ℕ × ℕ) := words Y η ×ˢ Icc 1 (LPrime Y)

@[simp] theorem card_full_sources (Y η : ℝ) : (fullSources Y η).card = I Y η := by
  simp [fullSources, I, M]

theorem full_sources_eventually_nonempty (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ Y : ℝ in atTop, (fullSources Y η).Nonempty := by
  filter_upwards [ell_tendsto.eventually_ge_atTop 1] with Y hell
  apply card_pos.mp
  rw [card_full_sources]
  exact Nat.mul_pos (M_pos Y hη hη1) (by unfold LPrime; omega)

/-- The full source moment uses the original class average at each
individual incidence. -/
def fullSourceWeight (Y η : ℝ) (R : ℕ) : ℝ :=
  ∑ dj ∈ fullSources Y η, initialSourceWeightMean Y dj.1 dj.2 R

/-- The source average weighted by the target before any loss (3.51).
No comparison with the Poisson reference occurs in this identity. -/
theorem full_source_weight_tendsto (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (R : ℕ) (hR : 1 ≤ R) :
    Tendsto (fun Y : ℝ => fullSourceWeight Y η R / (I Y η : ℝ)) atTop
      (𝓝 (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2)) := by
  have h := finset_mean_tendsto_uniform atTop (fun Y => fullSources Y η)
    (fun Y dj => initialSourceWeightMean Y dj.1 dj.2 R)
    (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2)
    (full_sources_eventually_nonempty η hη hη1) ?_
  · simpa only [card_full_sources, fullSourceWeight] using h
  intro ε hε
  filter_upwards [initialSourceWeightMean_uniform R hR ε hε] with Y hY
  intro dj hdj
  have hd : dj.1 ∈ words Y η := (mem_product.mp hdj).1
  exact hY dj.1 (dilations_pos hd) (dilations_le hd) dj.2

/-- Every prescribed individual mark class also has the correct
original source average. -/
theorem full_source_label_tendsto (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (R : ℕ) (hR : 1 ≤ R) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Tendsto (fun Y : ℝ =>
      (∑ dj ∈ fullSources Y η,
        initialSourceMarkMean Y dj.1 dj.2 (fun u => u % 2 ^ R = γ.val.val)) /
          (I Y η : ℝ)) atTop (𝓝 (LambertDigits.Digits.Laws.elementaryMarkDensity R γ)) := by
  have h := finset_mean_tendsto_uniform atTop (fun Y => fullSources Y η)
    (fun Y dj => initialSourceMarkMean Y dj.1 dj.2 (fun u => u % 2 ^ R = γ.val.val))
    (LambertDigits.Digits.Laws.elementaryMarkDensity R γ)
    (full_sources_eventually_nonempty η hη hη1) ?_
  · simpa only [card_full_sources] using h
  intro ε hε
  filter_upwards [elementary_initialSourceMarkMean_uniform R hR γ ε hε] with Y hY
  intro dj hdj
  have hd : dj.1 ∈ words Y η := (mem_product.mp hdj).1
  exact hY dj.1 (dilations_pos hd) (dilations_le hd) dj.2

#print axioms full_source_weight_tendsto
#print axioms full_source_label_tendsto

end LambertDigits.Poisson.Hits
