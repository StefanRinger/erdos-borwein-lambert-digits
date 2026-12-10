import LambertDigits.Poisson.Hits.MarksInitial
import LambertDigits.Digits.Laws.Marks

/-!
# The source moment weighted by the target

The landing probability is not replaced here by the total intensity.
In the original initial class average, the source weight determined
before reading tends to ∑γ πγ² uniformly in (d,j). The deletion,
boundary and coupling costs still to be paid separately belong to
the transfer from this source moment to Fλ of the actual reading field.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits

open LambertDigits.Arithmetic.Model.PaperParameter

/-- The target weight as a function solely of the integer source mark. -/
def sourceTargetWeight (R : ℕ) (u : ℕ) : ℝ :=
  ∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Digits.Laws.elementaryMarkDensity R γ *
    (if u % 2 ^ R = γ.val.val then 1 else 0)

/-- For an actual mark class, the weight is exactly its density. -/
theorem sourceTargetWeight_eq (R u : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (hγ : u % 2 ^ R = γ.val.val) :
    sourceTargetWeight R u = LambertDigits.Digits.Laws.elementaryMarkDensity R γ := by
  unfold sourceTargetWeight
  rw [sum_eq_single γ]
  · simp [hγ]
  · intro δ _ hδ
    have hne : u % 2 ^ R ≠ δ.val.val := by
      intro h
      apply hδ
      apply Subtype.ext
      apply Fin.ext
      exact h.symm.trans hγ
    simp [hne]
  · simp

/-- The actual first moment of the source weights determined in advance. -/
def initialSourceWeightMean (Y : ℝ) (d j R : ℕ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    sourceTargetWeight R (initialSourceMark Y d j s)

theorem initialSourceWeightMean_eq (Y : ℝ) (d j R : ℕ) :
    initialSourceWeightMean Y d j R =
      ∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Digits.Laws.elementaryMarkDensity R γ *
        initialSourceMarkMean Y d j (fun u => u % 2 ^ R = γ.val.val) := by
  unfold initialSourceWeightMean sourceTargetWeight initialSourceMarkMean
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro γ _
  apply sum_congr rfl
  intro s _
  ring

/-- Normalizing the first source moment by the target square sum,
uniformly over all source incidences under the original initial weights. -/
theorem initialSourceWeightMean_uniform (R : ℕ) (hR : 1 ≤ R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
      ∀ d : ℕ, 0 < d → d ≤ D Y → ∀ j : ℕ,
        |initialSourceWeightMean Y d j R -
          ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2| < ε := by
  intro ε hε
  have hγ : ∀ γ : LambertDigits.Digits.Laws.OddResidue R, ∀ᶠ Y : ℝ in atTop,
      ∀ d : ℕ, 0 < d → d ≤ D Y → ∀ j : ℕ,
        |initialSourceMarkMean Y d j (fun u => u % 2 ^ R = γ.val.val) -
          LambertDigits.Digits.Laws.elementaryMarkDensity R γ| < ε / 2 :=
    fun γ => elementary_initialSourceMarkMean_uniform R hR γ (ε / 2) (by positivity)
  filter_upwards [Filter.eventually_all.mpr hγ] with Y hY
  intro d hd hdD j
  rw [initialSourceWeightMean_eq]
  have hsum : (∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Digits.Laws.elementaryMarkDensity R γ *
      initialSourceMarkMean Y d j (fun u => u % 2 ^ R = γ.val.val)) -
      (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2) =
      ∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Digits.Laws.elementaryMarkDensity R γ *
        (initialSourceMarkMean Y d j (fun u => u % 2 ^ R = γ.val.val) -
          LambertDigits.Digits.Laws.elementaryMarkDensity R γ) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro γ _
    ring
  rw [hsum]
  calc
    _ ≤ ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        |LambertDigits.Digits.Laws.elementaryMarkDensity R γ *
          (initialSourceMarkMean Y d j (fun u => u % 2 ^ R = γ.val.val) -
            LambertDigits.Digits.Laws.elementaryMarkDensity R γ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ γ : LambertDigits.Digits.Laws.OddResidue R,
        LambertDigits.Digits.Laws.elementaryMarkDensity R γ * (ε / 2) := by
      apply sum_le_sum
      intro γ _
      have hnonneg := LambertDigits.Digits.Laws.marksDensities.nonneg
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR γ
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_left (hY γ d hd hdD j).le hnonneg
    _ = ε / 2 := by
      rw [← sum_mul, LambertDigits.Digits.Laws.marksDensities.sum_eq_one
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR, one_mul]
    _ < ε := by linarith

#print axioms initialSourceWeightMean_uniform

end LambertDigits.Poisson.Hits
