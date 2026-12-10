import LambertDigits.Arithmetic.Model.Density
import Mathlib.Order.Interval.Finset.Basic

/-! Positive natural prefix frequencies and actual arbitrarily late occurrences. -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: rem:log-positive-occurrence (Remark 3.17), positive natural
frequency bounds the original count below by half its limiting density.
-/
theorem naturalCountEventuallyLinear {A : Set ℕ} {p : ℝ} (hp : 0 < p)
    (hfreq : Tendsto (fun X : ℝ =>
      (LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X : ℝ) / X) atTop (𝓝 p)) :
    ∀ᶠ X : ℝ in atTop,
      (p / 2) * X ≤ (LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X : ℝ) := by
  filter_upwards [hfreq.eventually (le_mem_nhds (half_lt_self hp)),
    eventually_gt_atTop (0 : ℝ)] with X hsmall hX
  exact (le_div_iff₀ hX).mp hsmall

/-- Paper: rem:log-positive-occurrence (Remark 3.17), the actual positive
prefix count tends to infinity on all real scales.
-/
theorem naturalCountTendstoInfinity {A : Set ℕ} {p : ℝ} (hp : 0 < p)
    (hfreq : Tendsto (fun X : ℝ =>
      (LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X : ℝ) / X) atTop (𝓝 p)) :
    Tendsto (fun X : ℝ => (LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X : ℝ))
      atTop atTop :=
  tendsto_atTop_mono' atTop (naturalCountEventuallyLinear hp hfreq)
    ((tendsto_const_mul_atTop_of_pos (half_pos hp)).mpr tendsto_id)

/-- Paper: rem:log-positive-occurrence (Remark 3.17), every set of
positions with positive natural frequency is infinite.
-/
theorem infiniteOfPositiveNaturalFrequency {A : Set ℕ} {p : ℝ} (hp : 0 < p)
    (hfreq : Tendsto (fun X : ℝ =>
      (LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X : ℝ) / X) atTop (𝓝 p)) :
    A.Infinite := by
  intro hfinite
  have hgrowth := naturalCountTendstoInfinity hp hfreq
  obtain ⟨X, hX⟩ :=
    (hgrowth.eventually_ge_atTop ((hfinite.toFinset.card : ℝ) + 1)).exists
  have hcount : LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X ≤ hfinite.toFinset.card := by
    unfold LambertDigits.Arithmetic.Model.prefixCount
    apply Finset.card_le_card
    intro n hn
    exact hfinite.mem_toFinset.mpr (Finset.mem_filter.mp hn).2
  have hcountR : (LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X : ℝ) ≤
      (hfinite.toFinset.card : ℝ) := by exact_mod_cast hcount
  linarith

/-- Paper: rem:log-positive-occurrence (Remark 3.17), arbitrarily late
occurrences; this conclusion supplies no effective first-occurrence bound.
-/
theorem arbitrarilyLateOfPositiveNaturalFrequency {A : Set ℕ} {p : ℝ} (hp : 0 < p)
    (hfreq : Tendsto (fun X : ℝ =>
      (LambertDigits.Arithmetic.Model.prefixCount (fun n => n ∈ A) X : ℝ) / X) atTop (𝓝 p)) :
    ∀ N : ℕ, ∃ n ∈ A, N < n :=
  (infiniteOfPositiveNaturalFrequency hp hfreq).exists_gt

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.naturalCountEventuallyLinear
#print axioms LambertDigits.Foundations.Analytic.naturalCountTendstoInfinity
#print axioms LambertDigits.Foundations.Analytic.infiniteOfPositiveNaturalFrequency
#print axioms LambertDigits.Foundations.Analytic.arbitrarilyLateOfPositiveNaturalFrequency
