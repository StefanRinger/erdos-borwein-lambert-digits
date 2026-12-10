import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.ProgressionCosts
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandParameters
import LambertDigits.Averages.Basic.Harmonic

/-!
# Polynomial sub-window parameters

The word length is exactly `floor(log D/log B)`, represented by `Nat.log`, and
the width is `D³`. To simplify uniform bounds, the Fejér multiplier is enlarged
to `D`, the band accuracy parameter to `2TF+4`, and the prime cutoff parameter
to an explicit constant times `D⁶`. These are auxiliary proof choices; their
logarithms remain `O(log D)` and the final entropy rate is unchanged. None of
these parameters depends on `L`, `N`, or the arithmetic function beyond its
prime bound `M`.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The exact paper word length, using the integer logarithm (the relevant section).
-/
def subwindowLength (B D : ℕ) : ℕ := Nat.log B D

/-- The word length agrees with the paper's real-floor formula (the relevant section).
-/
theorem subwindowLength_eq_floor (B D : ℕ) :
    subwindowLength B D = ⌊log D / log B⌋₊ :=
  (natFloor_logb_natCast B D).symm

/-- The polynomial width `W=D³` from the relevant section.
-/
def subwindowWidth (D : ℕ) : ℕ := D ^ 3

/-- The number of word cells `s₀=B^ℓ` in Proposition.
-/
def subwindowGridBase (B D : ℕ) : ℕ := B ^ subwindowLength B D

/-- The enlarged Fejér cutoff `F=s₀D`, independent of the progression modulus
(Proposition, auxiliary parameter replacement).
-/
def subwindowFrequency (B D : ℕ) : ℕ := subwindowGridBase B D * D

/-- The number of corners at the selected width and word length (the relevant section).
-/
def subwindowSize (B D : ℕ) : ℕ :=
  subwindowCornerCount D (subwindowWidth D) (subwindowLength B D)

/-- Integer band-accuracy parameter `κ=2TF+4`, replacing the smaller logarithmic
choice without changing the final entropy rate.
-/
def subwindowAccuracy (B D : ℕ) : ℕ := 2 * subwindowSize B D * subwindowFrequency B D + 4

/-- The local phase-mass bound `G=max(1,2πMTF)` from Proposition.
-/
noncomputable def subwindowPhaseMass (B D : ℕ) (M : ℝ) : ℝ :=
  max 1 (2 * Real.pi * M * subwindowSize B D * subwindowFrequency B D)

/-- The coefficient of the degree-six prime cutoff; only the absolute band
scale and the prime bound occur.
-/
noncomputable def subwindowCutoffCoefficient (A : ℕ) (M : ℝ) : ℝ :=
  48 * A * (2 * Real.pi * M + 8) + 10

/-- Explicit prime cutoff `u=U(M)D⁶`, with no dependence on the progression
modulus or sample size.
-/
noncomputable def subwindowPrimeCutoff (A D : ℕ) (M : ℝ) : ℝ :=
  subwindowCutoffCoefficient A M * (D : ℝ) ^ 6

/-- The grid base is at most `D`, directly from the integer logarithm (the relevant section).
-/
theorem subwindowGridBase_le {B D : ℕ} (hD : D ≠ 0) : subwindowGridBase B D ≤ D :=
  Nat.pow_log_le_self B hD

/-- The word length is at most `D` (the relevant section).
-/
theorem subwindowLength_le (B D : ℕ) : subwindowLength B D ≤ D := Nat.log_le_self B D

/-- Every fixed lower bound on the word length follows from the corresponding
base power.
-/
theorem le_subwindowLength {B D k : ℕ} (hB : 2 ≤ B) (hD : B ^ k ≤ D) :
    k ≤ subwindowLength B D := Nat.le_log_of_pow_le (by omega) hD

/-- The logarithmic length has a one-digit real rounding error (the relevant section).
-/
theorem subwindowLength_log_bounds {B D : ℕ} (hB : 2 ≤ B) (hD : 0 < D) :
    (subwindowLength B D : ℝ) * log B ≤ log D ∧
      log D < ((subwindowLength B D : ℝ) + 1) * log B := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hlo : ((B : ℝ) ^ subwindowLength B D) ≤ D := by
    exact_mod_cast subwindowGridBase_le (B := B) hD.ne'
  have hhi : (D : ℝ) < (B : ℝ) ^ (subwindowLength B D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < B) D
  have h₁ := log_le_log (pow_pos hb _) hlo
  have h₂ := log_lt_log hd hhi
  rw [log_pow] at h₁ h₂
  simpa only [Nat.cast_add, Nat.cast_one] using And.intro h₁ h₂

/-- A crude corner count suffices to keep all CRT parameters polynomial;
the sharper harmonic lower bound is proved separately for entropy (the relevant section).
-/
theorem subwindowCornerCount_le_mul (D W ℓ : ℕ) :
    subwindowCornerCount D W ℓ ≤ D * W := by
  rw [subwindowCornerCount_eq_sum]
  calc (∑ d : Fin D, W / ((d.val + 1) * ℓ)) ≤ ∑ _d : Fin D, W :=
        sum_le_sum fun d _ => Nat.div_le_self _ _
    _ = D * W := by simp

/-- The selected corner count is at most `D⁴` (Proposition, cutoff bound).
-/
theorem subwindowSize_le (B D : ℕ) : subwindowSize B D ≤ D ^ 4 := by
  exact (subwindowCornerCount_le_mul D (subwindowWidth D) (subwindowLength B D)).trans_eq
    (by simp only [subwindowWidth]; ring)

/-- The enlarged Fejér frequency cutoff is at most `D²`.
-/
theorem subwindowFrequency_le {B D : ℕ} (hD : D ≠ 0) :
    subwindowFrequency B D ≤ D ^ 2 := by
  exact (Nat.mul_le_mul_right D (subwindowGridBase_le (B := B) hD)).trans_eq (by ring)

/-- The combined phase budget `TF` has degree at most six.
-/
theorem subwindowSize_mul_frequency_le {B D : ℕ} (hD : D ≠ 0) :
    subwindowSize B D * subwindowFrequency B D ≤ D ^ 6 := by
  exact (Nat.mul_le_mul (subwindowSize_le B D) (subwindowFrequency_le hD)).trans_eq
    (by ring)

/-- The prescribed accuracy is at least four.
-/
theorem four_le_subwindowAccuracy (B D : ℕ) : 4 ≤ subwindowAccuracy B D := by
  unfold subwindowAccuracy
  omega

/-- The accuracy parameter has the coarse degree-six upper bound needed for
the cutoff uniformity.
-/
theorem subwindowAccuracy_le {B D : ℕ} (hD : 1 ≤ D) :
    subwindowAccuracy B D ≤ 6 * D ^ 6 := by
  have h := subwindowSize_mul_frequency_le (B := B) (by omega : D ≠ 0)
  have hpow : 1 ≤ D ^ 6 := one_le_pow₀ hD
  dsimp only [subwindowAccuracy]
  nlinarith

/-- The phase-mass parameter is at most `(2πM+1)D⁶`.
-/
theorem subwindowPhaseMass_le {B D : ℕ} (hD : 1 ≤ D) {M : ℝ} (hM : 0 ≤ M) :
    subwindowPhaseMass B D M ≤ (2 * Real.pi * M + 1) * (D : ℝ) ^ 6 := by
  have hTF : (subwindowSize B D : ℝ) * subwindowFrequency B D ≤ (D : ℝ) ^ 6 := by
    exact_mod_cast subwindowSize_mul_frequency_le (B := B) (by omega : D ≠ 0)
  have hpow : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hD)
  have hcoef : 0 ≤ 2 * Real.pi * M := by positivity
  apply max_le
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hTF hcoef]

/-- The explicit degree-six cutoff dominates the exact band-CRT requirement,
with all parameters fixed independently of `L` and `N`.
-/
theorem subwindowPrimeCutoff_ge_band {A B D : ℕ} (hD : 1 ≤ D) {M : ℝ} (hM : 0 ≤ M) :
    48 * A * (subwindowPhaseMass B D M + subwindowAccuracy B D + 1) ≤
      subwindowPrimeCutoff A D M := by
  have hG := subwindowPhaseMass_le (B := B) hD hM
  have hκ : (subwindowAccuracy B D : ℝ) ≤ 6 * (D : ℝ) ^ 6 := by
    exact_mod_cast subwindowAccuracy_le (B := B) hD
  have hpow : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hD)
  have hs : subwindowPhaseMass B D M + subwindowAccuracy B D + 1 ≤
      (2 * Real.pi * M + 8) * (D : ℝ) ^ 6 := by linarith
  have h := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 48 * A)
  dsimp only [subwindowPrimeCutoff, subwindowCutoffCoefficient]
  nlinarith

/-- The polynomial prime cutoff is at least ten.
-/
theorem ten_le_subwindowPrimeCutoff {A D : ℕ} (hD : 1 ≤ D) {M : ℝ} (hM : 0 ≤ M) :
    10 ≤ subwindowPrimeCutoff A D M := by
  have hpow : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hD)
  have hcoef : 0 ≤ 48 * (A : ℝ) * (2 * Real.pi * M + 8) := by positivity
  dsimp only [subwindowPrimeCutoff, subwindowCutoffCoefficient]
  nlinarith

end LambertDigits.Averages
