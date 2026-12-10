import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.WordReduction

/-! # Short words in a fixed divisor-weighted average

The weights are chosen before the sample scale. The finite intersection of
the short-word comparison thresholds therefore preserves their quantifier
order in Theorem.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- Any fixed nonnegative divisor-weighted entropy average is eventually
nonnegative, including for word lengths larger than the tomography length. -/
theorem eventually_weighted_entropy_nonneg {B D : ℕ} (hB : 0 < B)
    (α : ℝ) (r : ℕ) (w : Fin D → ℝ) (hw : ∀ d, 0 ≤ w d) :
    ∀ᶠ N : ℝ in atTop, 0 ≤ ∑ d : Fin D, w d *
      blockEntropy B r (dyadicFreq B r α (N / (d.val + 1 : ℕ))) := by
  have hall : ∀ᶠ N : ℝ in atTop, ∀ d : Fin D, 1 ≤ N / (d.val + 1 : ℕ) := by
    apply eventually_all.mpr
    intro d
    exact (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < (d.val + 1 : ℕ)))
      (eventually_ge_atTop 1)
  filter_upwards [hall] with N hN
  exact sum_nonneg fun d _ => mul_nonneg (hw d)
    (blockEntropy_dyadicFreq_nonneg hB r α (N / (d.val + 1 : ℕ)) (hN d))

/-- Lemma and the dyadic shift comparison commute with any fixed finite
probability distribution on the dilations.
-/
theorem eventually_weighted_wordEntropy_lower {B D ℓ r : ℕ} (hB : 2 ≤ B)
    (hr : 0 < r) (hrℓ : r ≤ ℓ) (α : ℝ) (w : Fin D → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hsum : ∑ d : Fin D, w d = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop,
      (r : ℝ) / ℓ * (∑ d : Fin D, w d *
        blockEntropy B ℓ (dyadicFreq B ℓ α (N / (d.val + 1 : ℕ)))) -
          2 * (r : ℝ) ^ 2 * logb 2 B / ℓ - ε ≤
        ∑ d : Fin D, w d *
          blockEntropy B r (dyadicFreq B r α (N / (d.val + 1 : ℕ))) := by
  have hpoint := eventually_dyadic_wordEntropy_lower hB hr hrℓ α hε
  have hall : ∀ᶠ N : ℝ in atTop, ∀ d : Fin D,
      (r : ℝ) / ℓ * blockEntropy B ℓ (dyadicFreq B ℓ α (N / (d.val + 1 : ℕ))) -
          2 * (r : ℝ) ^ 2 * logb 2 B / ℓ - ε ≤
        blockEntropy B r (dyadicFreq B r α (N / (d.val + 1 : ℕ))) := by
    apply eventually_all.mpr
    intro d
    exact (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < (d.val + 1 : ℕ))) hpoint
  filter_upwards [hall] with N hN
  have hweighted := sum_le_sum fun d (_ : d ∈ (univ : Finset (Fin D))) =>
    mul_le_mul_of_nonneg_left (hN d) (hw d)
  have hscale : (∑ d : Fin D, w d * ((r : ℝ) / ℓ *
      blockEntropy B ℓ (dyadicFreq B ℓ α (N / (d.val + 1 : ℕ))))) =
      (r : ℝ) / ℓ * ∑ d : Fin D, w d *
        blockEntropy B ℓ (dyadicFreq B ℓ α (N / (d.val + 1 : ℕ))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  simpa only [mul_sub, sum_sub_distrib, hscale, ← sum_mul, hsum, one_mul] using hweighted

/-- Converting a long-word lower bound to a short-word lower bound costs the
explicit boundary term and an arbitrarily small final tolerance.
-/
theorem eventually_weighted_entropy_transfer {B D ℓ r : ℕ} (hB : 2 ≤ B)
    (hr : 0 < r) (hrℓ : r ≤ ℓ) (α : ℝ) (w : Fin D → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hsum : ∑ d : Fin D, w d = 1) (δ : ℝ)
    (hlong : ∀ ε > 0, ∀ᶠ N : ℝ in atTop,
      (1 - δ) * ((ℓ : ℝ) * logb 2 B) - ε ≤
        ∑ d : Fin D, w d *
          blockEntropy B ℓ (dyadicFreq B ℓ α (N / (d.val + 1 : ℕ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop,
      (1 - δ) * ((r : ℝ) * logb 2 B) -
          2 * (r : ℝ) ^ 2 * logb 2 B / ℓ - ε ≤
        ∑ d : Fin D, w d *
          blockEntropy B r (dyadicFreq B r α (N / (d.val + 1 : ℕ))) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hr.trans_le hrℓ
  have hratio0 : 0 ≤ (r : ℝ) / ℓ := by positivity
  have hratio1 : (r : ℝ) / ℓ ≤ 1 :=
    (div_le_one hℓpos).mpr (by exact_mod_cast hrℓ)
  filter_upwards [hlong (ε / 2) (by positivity),
    eventually_weighted_wordEntropy_lower hB hr hrℓ α w hw hsum
      (by positivity : 0 < ε / 2)] with N hlongN hshortN
  have hscaled := mul_le_mul_of_nonneg_left hlongN hratio0
  have hcapacity : (r : ℝ) / ℓ * ((1 - δ) * ((ℓ : ℝ) * logb 2 B)) =
      (1 - δ) * ((r : ℝ) * logb 2 B) := by field_simp
  rw [mul_sub, hcapacity] at hscaled
  have herror : (r : ℝ) / ℓ * (ε / 2) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right hratio1 (by positivity)).trans_eq (one_mul _)
  linarith

end LambertDigits.Averages
