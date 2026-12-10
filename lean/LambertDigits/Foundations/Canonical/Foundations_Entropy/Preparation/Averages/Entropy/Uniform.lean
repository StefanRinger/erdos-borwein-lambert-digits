import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Pinsker

/-! # Entropy deficits force finite word frequencies to be uniform

For a finite alphabet, relative entropy against the uniform vector is exactly
`log(2)` times the entropy deficit in bits. The finite Pinsker estimate therefore
turns maximal block entropy into uniform word frequencies.
-/

open Finset Real Filter Topology

namespace LambertDigits.Averages

/-- Entropy in bits of a finite real vector, used for finite-law continuity
and for the entropy deficit in Theorems.
-/
noncomputable def finiteEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  (∑ a, negMulLog (p a)) / log 2

/-- The uniform finite vector has total mass one.
-/
theorem sum_uniform {α : Type*} [Fintype α] [Nonempty α] :
    (∑ _a : α, 1 / (Fintype.card α : ℝ)) = 1 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Relative entropy against the uniform finite vector is the entropy deficit
in nats.
-/
theorem finiteKL_uniform_eq_entropy_gap {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : ∑ a, p a = 1) :
    finiteKL p (fun _ => 1 / (Fintype.card α : ℝ)) =
      log 2 * (logb 2 (Fintype.card α) - finiteEntropy p) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht (a : α) : p a * log (p a / (1 / (Fintype.card α : ℝ))) =
      p a * log (Fintype.card α) - negMulLog (p a) := by
    by_cases h : p a = 0
    · simp only [h, zero_mul, negMulLog_zero, sub_zero]
    · rw [one_div, div_inv_eq_mul, log_mul h hc, negMulLog]
      ring
  unfold finiteKL
  simp_rw [ht]
  rw [sum_sub_distrib, ← sum_mul, hp, one_mul]
  unfold logb finiteEntropy
  field_simp [Sample.log_two_pos'.ne']

/-- Every coordinate discrepancy is bounded by the finite `L¹` distance.
-/
theorem abs_sub_le_finiteL1 {α : Type*} [Fintype α] (p q : α → ℝ) (a : α) :
    |p a - q a| ≤ finiteL1 p q :=
  single_le_sum (f := fun b => |p b - q b|) (fun _ _ => abs_nonneg _) (mem_univ a)

/-- The finite `L¹` distance is nonnegative.
-/
theorem finiteL1_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ finiteL1 p q :=
  sum_nonneg fun _ _ => abs_nonneg _

namespace Sample

variable {ι α : Type*} [Fintype α] [DecidableEq α] (S : LambertDigits.Averages.Sample ι)

/-- An observable's law has mass one on the complete finite alphabet.
-/
theorem sum_law_univ (X : ι → α) : ∑ a, S.law X a = 1 := by
  unfold law
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) S.w, S.sum_w]

/-- The sample entropy equals the entropy of its complete finite law.
-/
theorem H_eq_finiteEntropy (X : ι → α) : S.H X = finiteEntropy (S.law X) :=
  S.H_eq_sum_of_mapsTo X univ (fun _ _ => mem_univ _)

/-- **Finite Pinsker bound from entropy deficit.** The fixed nonoptimal constant
has no effect on the logarithmic-normality conclusion of Theorem.
-/
theorem finiteL1_uniform_sq_le_entropy_gap [Nonempty α] (X : ι → α) :
    finiteL1 (S.law X) (fun _ => 1 / (Fintype.card α : ℝ)) ^ 2 ≤
      4 * log 2 * (logb 2 (Fintype.card α) - S.H X) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := finiteL1_sq_le_four_mul_finiteKL (S.law X)
    (fun _ => 1 / (Fintype.card α : ℝ)) (S.law_nonneg X)
    (fun _ => one_div_pos.mpr hc) (S.sum_law_univ X) sum_uniform
  rw [finiteKL_uniform_eq_entropy_gap _ (S.sum_law_univ X), ← S.H_eq_finiteEntropy X] at h
  simpa only [mul_assoc] using h

end Sample

/-- Maximal limiting entropy forces `L¹` convergence of the complete finite law. The samples and observables may both vary along any filter.
-/
theorem finiteL1_law_uniform_tendsto_zero_of_entropy {ν ι α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {l : Filter ν}
    (S : ν → Sample ι) (X : ν → ι → α)
    (hH : Tendsto (fun n => (S n).H (X n)) l (𝓝 (logb 2 (Fintype.card α)))) :
    Tendsto (fun n => finiteL1 ((S n).law (X n))
      (fun _ => 1 / (Fintype.card α : ℝ))) l (𝓝 0) := by
  have hgap : Tendsto (fun n => 4 * log 2 *
      (logb 2 (Fintype.card α) - (S n).H (X n))) l (𝓝 0) := by
    have hc : Tendsto (fun _ : ν => logb 2 (Fintype.card α))
        l (𝓝 (logb 2 (Fintype.card α))) := tendsto_const_nhds
    simpa only [sub_self, mul_zero] using
      (hc.sub hH).const_mul (4 * log 2)
  have hroot := continuous_sqrt.continuousAt.tendsto.comp hgap
  rw [sqrt_zero] at hroot
  exact squeeze_zero (fun n => finiteL1_nonneg _ _) (fun n =>
    le_sqrt_of_sq_le ((S n).finiteL1_uniform_sq_le_entropy_gap (X n))) hroot

/-- Every word probability converges to the uniform probability when its finite
block entropy converges to the maximum.
-/
theorem law_tendsto_uniform_of_entropy {ν ι α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {l : Filter ν} (S : ν → Sample ι) (X : ν → ι → α)
    (hH : Tendsto (fun n => (S n).H (X n)) l (𝓝 (logb 2 (Fintype.card α)))) (a : α) :
    Tendsto (fun n => (S n).law (X n) a) l (𝓝 (1 / (Fintype.card α : ℝ))) := by
  have hL1 := finiteL1_law_uniform_tendsto_zero_of_entropy S X hH
  have habs : Tendsto (fun n => |(S n).law (X n) a - 1 / (Fintype.card α : ℝ)|)
      l (𝓝 0) := squeeze_zero (fun n => abs_nonneg _)
        (fun n => abs_sub_le_finiteL1 ((S n).law (X n))
          (fun _ => 1 / (Fintype.card α : ℝ)) a) hL1
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

end LambertDigits.Averages
