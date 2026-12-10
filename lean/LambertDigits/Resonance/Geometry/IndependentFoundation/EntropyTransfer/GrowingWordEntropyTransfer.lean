import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyCoupling
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative transfer for growing word alphabets

A total-variation error tending to zero is enough for normalized entropy
of words whose lengths tend to infinity. The explicit loss is
`log 2 / (L * log B) + TV`; no alphabet-dependent continuity modulus is
used. The two laws may live on different underlying probability spaces.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

/-- The normalized entropy deficit of an actual finite word law. -/
def wordLawDeficit (B L : ℕ) (p : Fin (B ^ L) → ℝ) : ℝ :=
  1 - finiteEntropy p / ((L : ℝ) * log B)

/-- The explicit entropy loss is uniform in the length of the word. -/
theorem abs_wordLawDeficit_sub_le_finiteTV {B L : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (p q : Fin (B ^ L) → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    |wordLawDeficit B L p - wordLawDeficit B L q| ≤
      log 2 / ((L : ℝ) * log B) + finiteTV p q := by
  have hB0 : 0 < B := by omega
  letI : Nonempty (Fin (B ^ L)) := ⟨⟨0, pow_pos hB0 L⟩⟩
  have hcap : 0 < (L : ℝ) * log B :=
    mul_pos (by exact_mod_cast hL)
      (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
  have h := abs_finiteEntropy_sub_le_finiteTV p q hp0 hq0 hp hq
  simp only [Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  have heq : |wordLawDeficit B L p - wordLawDeficit B L q| =
      |finiteEntropy p - finiteEntropy q| / ((L : ℝ) * log B) := by
    unfold wordLawDeficit
    rw [show (1-finiteEntropy p/((L : ℝ)*log B)) -
        (1-finiteEntropy q/((L : ℝ)*log B)) =
        -(finiteEntropy p-finiteEntropy q)/((L : ℝ)*log B) by ring]
    rw [abs_div, abs_neg, abs_of_pos hcap]
  rw [heq]
  calc
    _ ≤ (log 2 + finiteTV p q * ((L : ℝ)*log B)) /
        ((L : ℝ)*log B) := div_le_div_of_nonneg_right h hcap.le
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hcap.ne']

/-- The explicit overhead vanishes solely because the word length grows. -/
theorem word_entropy_flag_cost_tendsto_zero {B : ℕ}
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun N => log 2 / ((L N : ℝ) * log B)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat.comp hL).const_mul (log 2 / log B)
  simpa only [Function.comp_apply, mul_zero] using
    h.congr (fun N => by simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev]; ring)

/-- A dimension-uniform transfer for two varying probability vectors.
The alphabet changes with N; the proof applies the finite quantitative
bound separately at each N before taking a scalar limit. -/
theorem tendsto_wordLawDeficit_difference {B : ℕ} (hB : 2 ≤ B)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (p q : ∀ N, Fin (B ^ L N) → ℝ)
    (hp0 : ∀ N a, 0 ≤ p N a) (hq0 : ∀ N a, 0 ≤ q N a)
    (hp : ∀ᶠ N : ℕ in atTop, ∑ a, p N a = 1)
    (hq : ∀ᶠ N : ℕ in atTop, ∑ a, q N a = 1)
    (hTV : Tendsto (fun N => finiteTV (p N) (q N)) atTop (𝓝 0)) :
    Tendsto (fun N => wordLawDeficit B (L N) (p N) -
      wordLawDeficit B (L N) (q N)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun N => log 2 / ((L N : ℝ)*log B) +
      finiteTV (p N) (q N)) atTop (𝓝 0) := by
    simpa only [add_zero] using (word_entropy_flag_cost_tendsto_zero L hL (B := B)).add hTV
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun N => abs_nonneg _) _ hbound
  filter_upwards [hL.eventually_gt_atTop 0, hp, hq] with N hLN hpN hqN
  exact abs_wordLawDeficit_sub_le_finiteTV hB hLN (p N) (q N)
    (hp0 N) (hq0 N) hpN hqN

/-- Vanishing normalized entropy deficit transfers across any vanishing
TV approximation on the growing word alphabet. -/
theorem wordLawDeficit_tendsto_zero_of_finiteTV {B : ℕ} (hB : 2 ≤ B)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (p q : ∀ N, Fin (B ^ L N) → ℝ)
    (hp0 : ∀ N a, 0 ≤ p N a) (hq0 : ∀ N a, 0 ≤ q N a)
    (hp : ∀ᶠ N : ℕ in atTop, ∑ a, p N a = 1)
    (hq : ∀ᶠ N : ℕ in atTop, ∑ a, q N a = 1)
    (hTV : Tendsto (fun N => finiteTV (p N) (q N)) atTop (𝓝 0))
    (hmodel : Tendsto (fun N => wordLawDeficit B (L N) (q N)) atTop (𝓝 0)) :
    Tendsto (fun N => wordLawDeficit B (L N) (p N)) atTop (𝓝 0) := by
  have h := (tendsto_wordLawDeficit_difference hB L hL p q hp0 hq0 hp hq hTV).add hmodel
  simpa only [sub_add_cancel, add_zero] using h

end
end LambertDigits.Digits.Foundation.EntropyTransfer
