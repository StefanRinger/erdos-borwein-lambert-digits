import LambertDigits.Foundations.Analytic.GeometricTails
import LambertDigits.Normality.Divergence.SignedTailBridge

/-! Exact identification of the strict real tail with the existing
integer-index tail. The +1 is a reindexing, not a changed cutoff. -/
noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:tail (Lemma F.5), the real tail at integer cuts
is exactly the original scaled absolute tail, with no change of a summand
or of either strict endpoint. The identity needs no summability input.
-/
theorem forwardGeometricTailEqScaled (g : ℕ → ℤ) (b : ℝ) (m r H : ℕ) :
    forwardGeometricTail (fun n => (g n : ℝ)) b m (r : ℝ) (H : ℝ) =
      scaledForwardTail g b m r H := by
  unfold forwardGeometricTail scaledForwardTail natTail
  rw [← Nat.cast_add, Nat.floor_natCast, Real.rpow_natCast]
  congr 1
  let F : ℕ → ℝ := fun j =>
    if r + H + 1 ≤ j then |(g (m + j) : ℝ)| / b ^ j else 0
  have hs : Function.support F ⊆ Set.range Nat.succ := by
    intro j hj
    have hcut : r + H + 1 ≤ j := by
      by_contra hn
      exact hj (by simp only [F, if_neg hn])
    exact ⟨j - 1, by omega⟩
  have he := Nat.succ_injective.tsum_eq hs
  calc
    (∑' j : ℕ, if r + H + 1 ≤ j then |(g (m + j) : ℝ)| / b ^ j else 0) =
      ∑' j : ℕ, F (j + 1) := he.symm
    _ = _ := by
      apply tsum_congr
      intro j
      simp only [F, Nat.add_le_add_iff_right]
      simp only [Nat.add_assoc]

/-- Paper: lem:tail (Lemma F.5), a linear fractional coefficient
moment gives absolute summability of the complete original series,
including an unrestricted coefficient at index zero. -/
theorem realAbsoluteSeriesSummableOfMoment {B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : ∀ n : ℕ, 0 < n → |(g n : ℝ)| ^ η ≤ C * (n : ℝ)) :
    Summable (fun n : ℕ => |(g n : ℝ)| / (B : ℝ) ^ n) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := by linarith
  have hfrac := summable_fractional_shifted_linear hBr hη hbound 0
  have hs := summable_of_summable_fractional
    (fun j : ℕ => |(g (0 + j + 1) : ℝ)| / (B : ℝ) ^ (j + 1))
    (fun j => div_nonneg (abs_nonneg _) (pow_nonneg hB0.le _)) hη hη1 hfrac
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.zero_add] using hs

/-- Paper: lem:tail (Lemma F.5), the same genuine pointwise
fractional bound gives summability of the original signed series. -/
theorem realSignedSeriesSummableOfMoment {B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : ∀ n : ℕ, 0 < n → |(g n : ℝ)| ^ η ≤ C * (n : ℝ)) :
    Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  apply summable_norm_iff.mp
  simpa only [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hB0 _)] using
    realAbsoluteSeriesSummableOfMoment hB hη hη1 hbound

end LambertDigits.Foundations.Analytic
