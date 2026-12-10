import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AGlobalExceptions
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FarTailCutoff

/-! # The actual non-strict far-tail exception in A tends to zero -/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem aFarBadMass_tendsto_zero (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (c t L : ℕ) (hc : 2 ≤ c) (ht : 0 < t)
    {η C A : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ) ^ η ≤ 2) (hsmallA : A ^ η ≤ 3 / 2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C * A ^ v)
    (J : ℕ → ℕ)
    (hJ : ∀ᶠ N in atTop, logarithmicTailCutoff (((c ^ t : ℕ) : ℝ) ^ η) N ≤ J N) :
    Tendsto (fun N => aFarBadMass G c t L N (J N)) atTop (𝓝 0) := by
  have hB : 2 ≤ c ^ t := by
    have h := one_lt_pow₀ (by omega : 1 < c) ht.ne'
    omega
  have hδ : (0 : ℝ) < 1 / (8 * ((c ^ t : ℕ) : ℝ) ^ L) := by positivity
  have hl := profile_farTail_exception_tendsto_zero_of_larger_cutoff G hG0
    hη hη1 hC hA hG1 hsmallA hgrowth hB hδ J hJ
  apply squeeze_zero' (Eventually.of_forall (fun N => by
    unfold aFarBadMass dyadicMean
    positivity)) _ hl
  filter_upwards [] with N
  unfold aFarBadMass dyadicMean
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp hn).1, ?_⟩
  apply lt_of_lt_of_le _ (mem_filter.mp hn).2
  have hp : (0 : ℝ) < ((c ^ t : ℕ) : ℝ) ^ L := by positivity
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

end LambertDigits.Digits.Foundation.Resonant
