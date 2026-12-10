import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveWeights
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ParameterBounds

/-!
# Uniform quantitative octave loss

The remainder loss is multiplied by the exact density. All constants and the
large-divisor threshold are chosen before the arithmetic function or words.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The number of bits in the octave corner vector. -/
noncomputable def octaveBitBudget (B D : ℕ) : ℝ :=
  (octaveSize B D : ℝ) * subwindowLength B D * logb 2 B

/-- The exact loss after averaging all residue classes. -/
noncomputable def octaveRawLoss (B A : ℕ) (Cvar M : ℝ) (D : ℕ) : ℝ :=
  octaveDensity D * subwindowNearBudget A Cvar M D +
    (21 / 4 : ℝ) * octaveSize B D + 1

/-- The octave bit budget dominates a fixed multiple of the window length. -/
theorem octaveBitBudget_ge {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) :
    (D : ℝ) ^ 3 * logb 2 B / 4 ≤ octaveBitBudget B D := by
  have hb : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  calc (D : ℝ) ^ 3 * logb 2 B / 4 = ((D : ℝ) ^ 3 / 4) * logb 2 B := by ring
    _ ≤ octaveBitBudget B D :=
      mul_le_mul_of_nonneg_right (octaveSize_mul_length_lower hD hℓ) hb

/-- Positivity of the normalization in the large-divisor range. -/
theorem octaveBitBudget_pos {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) : 0 < octaveBitBudget B D := by
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have hd : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  exact lt_of_lt_of_le (by positivity) (octaveBitBudget_ge hB hD hℓ)

/-- Density times the single-site remainder cost gives the first loss term. -/
theorem octave_near_loss_le (A : ℕ) {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M)
    {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D) (hℓ : 1 ≤ subwindowLength B D)
    (hlog : 1 ≤ log (D : ℝ)) (hll : 1 ≤ log (log (D : ℝ))) :
    (octaveDensity D * subwindowNearBudget A Cvar M D) / octaveBitBudget B D ≤
      (4 * subwindowNearCoefficient A Cvar M / logb 2 B) *
        (octaveDensity D * log (log D)) := by
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have hd : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hk := octaveBitBudget_pos hB hD hℓ
  have hn := mul_le_mul_of_nonneg_left (subwindowNearBudget_le A hC hM hD hlog hll)
    (octaveDensity_nonneg D)
  have hc := subwindowNearCoefficient_pos (M := M) A hC
  have hr := octaveDensity_nonneg D
  calc _ ≤ (octaveDensity D *
        (subwindowNearCoefficient A Cvar M * (D : ℝ) ^ 3 * log (log D))) /
          octaveBitBudget B D := div_le_div_of_nonneg_right hn hk.le
    _ ≤ (octaveDensity D *
        (subwindowNearCoefficient A Cvar M * (D : ℝ) ^ 3 * log (log D))) /
          ((D : ℝ) ^ 3 * logb 2 B / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (octaveBitBudget_ge hB hD hℓ)
    _ = _ := by field_simp

/-- The single constant bit is absorbed into an inverse logarithm. -/
theorem octave_one_loss_le {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hlog : 0 < log (D : ℝ)) :
    1 / octaveBitBudget B D ≤ (4 / logb 2 B) / log D := by
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hd0 : (0 : ℝ) < D := by linarith
  have hlogD : log (D : ℝ) ≤ (D : ℝ) ^ 3 := by
    have h := log_le_self hd0.le
    have hsq : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hsq hd0.le
    nlinarith
  calc 1 / octaveBitBudget B D ≤ 1 / ((D : ℝ) ^ 3 * logb 2 B / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (octaveBitBudget_ge hB hD hℓ)
    _ = (4 / logb 2 B) / (D : ℝ) ^ 3 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlog hlogD

/-- The per-corner reconstruction loss is inversely logarithmic. -/
theorem octave_corner_loss_le {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D)
    (hBD : B ^ 2 ≤ D) (hlog : 0 < log (D : ℝ)) :
    ((21 / 4 : ℝ) * octaveSize B D) / octaveBitBudget B D ≤
      ((21 / 2 : ℝ) * log 2) / log D := by
  have hℓ : 1 ≤ subwindowLength B D := (by omega : 1 ≤ 2).trans
    (le_subwindowLength hB hBD)
  have hT0 : (octaveSize B D : ℝ) ≠ 0 := by exact_mod_cast (octaveSize_pos hD hℓ).ne'
  have hb : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlen : (0 : ℝ) < subwindowLength B D := by exact_mod_cast hℓ
  have heq : ((21 / 4 : ℝ) * octaveSize B D) / octaveBitBudget B D =
      ((21 / 4 : ℝ) * log 2) / ((subwindowLength B D : ℝ) * log B) := by
    dsimp only [octaveBitBudget, logb]
    field_simp
  rw [heq]
  calc _ ≤ ((21 / 4 : ℝ) * log 2) / (log D / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (half_log_le_subwindowLength_log hB hBD)
    _ = _ := by ring

/-- A positive loss coefficient depending only on fixed arithmetic parameters. -/
noncomputable def octaveDeficitCoefficient (B A : ℕ) (Cvar M : ℝ) : ℝ :=
  4 * (subwindowNearCoefficient A Cvar M + 1) / logb 2 B + (21 / 2 : ℝ) * log 2

/-- Positivity of the uniform loss coefficient. -/
theorem octaveDeficitCoefficient_pos {B : ℕ} (hB : 2 ≤ B) (A : ℕ)
    {Cvar M : ℝ} (hC : 0 ≤ Cvar) : 0 < octaveDeficitCoefficient B A Cvar M := by
  have hn := subwindowNearCoefficient_pos (M := M) A hC
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  unfold octaveDeficitCoefficient
  positivity

/-- The exact averaged raw loss has the claimed density-sensitive rate. -/
theorem octave_raw_loss_div_le (A : ℕ) {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M)
    {B D : ℕ} (hB : 2 ≤ B) (hD : 2 ≤ D) (hBD : B ^ 2 ≤ D)
    (hlog : 1 ≤ log (D : ℝ)) (hll : 1 ≤ log (log (D : ℝ))) :
    octaveRawLoss B A Cvar M D / octaveBitBudget B D ≤
      octaveDeficitCoefficient B A Cvar M *
        (octaveDensity D * (1 + log (log D)) + 1 / log D) := by
  have hℓ : 1 ≤ subwindowLength B D := (by omega : 1 ≤ 2).trans
    (le_subwindowLength hB hBD)
  have hn := octave_near_loss_le A hC hM hB hD hℓ hlog hll
  have ho := octave_one_loss_le hB hD hℓ (by linarith)
  have ht := octave_corner_loss_le hB hD hBD (by linarith)
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have hnear := subwindowNearCoefficient_pos (M := M) A hC
  have hrho := octaveDensity_nonneg D
  let a := 4 * subwindowNearCoefficient A Cvar M / logb 2 B
  let b := (21 / 2 : ℝ) * log 2 + 4 / logb 2 B
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb' : 0 ≤ b := by dsimp [b]; positivity
  have hcoef : octaveDeficitCoefficient B A Cvar M = a + b := by
    dsimp [octaveDeficitCoefficient, a, b]
    ring
  have hnear' : (octaveDensity D * subwindowNearBudget A Cvar M D) /
      octaveBitBudget B D ≤ a * (octaveDensity D * (1 + log (log D))) := by
    apply hn.trans
    dsimp [a]
    nlinarith [mul_nonneg ha hrho]
  have hsum : octaveRawLoss B A Cvar M D / octaveBitBudget B D ≤
      a * (octaveDensity D * (1 + log (log D))) + b * (1 / log D) := by
    calc _ = (octaveDensity D * subwindowNearBudget A Cvar M D) /
        octaveBitBudget B D + ((21 / 4 : ℝ) * octaveSize B D) /
        octaveBitBudget B D + 1 / octaveBitBudget B D := by
          unfold octaveRawLoss
          ring
      _ ≤ a * (octaveDensity D * (1 + log (log D))) +
        ((21 / 2 : ℝ) * log 2) / log D + (4 / logb 2 B) / log D :=
          add_le_add (add_le_add hnear' ht) ho
      _ = _ := by dsimp [b]; ring
  rw [hcoef]
  apply hsum.trans
  have h₁ := mul_nonneg hb' (mul_nonneg hrho (by linarith : 0 ≤ 1 + log (log (D : ℝ))))
  have h₂ := mul_nonneg ha (show 0 ≤ 1 / log (D : ℝ) by positivity)
  nlinarith

/-- A fixed coefficient and divisor threshold precede every later parameter. -/
theorem exists_octave_entropy_deficit_rate {B : ℕ} (hB : 2 ≤ B) (A : ℕ)
    {Cvar M : ℝ} (hC : 0 ≤ Cvar) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      2 ≤ D ∧ 1 ≤ subwindowLength B D ∧ 0 < octaveSize B D ∧
        octaveRawLoss B A Cvar M D / octaveBitBudget B D ≤
          C * (octaveDensity D * (1 + log (log D)) + 1 / log D) := by
  refine ⟨octaveDeficitCoefficient B A Cvar M, octaveDeficitCoefficient_pos hB A hC, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (B ^ 2),
    tendsto_log_natCast_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_natCast_atTop).eventually_ge_atTop 1]
    with D hD hBD hlog hll
  have hℓ : 1 ≤ subwindowLength B D := (by omega : 1 ≤ 2).trans
    (le_subwindowLength hB hBD)
  exact ⟨hD, hℓ, octaveSize_pos hD hℓ, octave_raw_loss_div_le A hC hM hB hD hBD hlog hll⟩

end LambertDigits.Averages
