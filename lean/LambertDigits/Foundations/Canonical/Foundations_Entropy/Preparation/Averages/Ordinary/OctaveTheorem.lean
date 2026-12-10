import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveAveraging
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.OctaveRate
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.EntropyScaling

/-!
# Quantitative octave tomography

The exact density loss survives residue averaging and short-word reduction.
The coefficient and divisor threshold precede the arithmetic function and word
length. The displayed weights depend only on the base and divisor cutoff.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The long-word octave estimate with its normalized density-sensitive rate. -/
theorem exists_octave_weighted_long_entropy {B : ℕ} (hB : 2 ≤ B)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      2 ≤ D ∧ 1 ≤ subwindowLength B D ∧ 0 < octaveSize B D ∧
      ∀ f : ℕ → ℤ, IsCompletelyAdditive f → PrimeBound f M →
        HasDivergentActivePrimes f → ∀ ε > 0, ∀ᶠ N : ℝ in atTop,
        (1 - C * (octaveDensity D * (1 + log (log D)) + 1 / log D)) *
            ((subwindowLength B D : ℝ) * logb 2 B) - ε ≤
          ∑ d : Fin D, octaveFinWeight B D d *
            blockEntropy B (subwindowLength B D)
              (dyadicFreq B (subwindowLength B D) (additiveSeries B f)
                (N / (d.val + 1 : ℕ))) := by
  obtain ⟨Cvar, hCvar, hraw⟩ := exists_octave_weighted_long_entropy_raw
  obtain ⟨C, hC, hrate⟩ := exists_octave_entropy_deficit_rate hB
    (bandScale bandMertensConstant) (by linarith : 0 ≤ Cvar) hM
  refine ⟨C, hC, ?_⟩
  filter_upwards [hraw B hB M hM, hrate] with D hrawD hrateD
  obtain ⟨hD, hℓ, hT, hrawD⟩ := hrawD
  refine ⟨hD, hℓ, hT, ?_⟩
  intro f hf hfM hactive ε hε
  have hTr : (0 : ℝ) < octaveSize B D := by exact_mod_cast hT
  have hscaled := (div_le_iff₀ (octaveBitBudget_pos hB hD hℓ)).mp hrateD.2.2.2
  have hloss : octaveRawLoss B (bandScale bandMertensConstant) Cvar M D /
      octaveSize B D ≤
      (C * (octaveDensity D * (1 + log (log D)) + 1 / log D)) *
        ((subwindowLength B D : ℝ) * logb 2 B) := by
    rw [div_le_iff₀ hTr]
    convert hscaled using 1
    dsimp only [octaveBitBudget]
    ring
  filter_upwards [hrawD f hf hfM hactive ε hε] with N hN
  change (subwindowLength B D : ℝ) * logb 2 B -
    octaveRawLoss B (bandScale bandMertensConstant) Cvar M D / octaveSize B D - ε ≤ _ at hN
  nlinarith only [hN, hloss]

/-- All short-word losses fit the fixed coefficient in the octave theorem. -/
theorem octave_total_word_loss_le {B D r : ℕ} (hB : 2 ≤ B)
    (hBD : B ^ 2 ≤ D) (hlog : 0 < log (D : ℝ))
    (hll : 0 ≤ log (log (D : ℝ))) {C : ℝ} (hC : 0 ≤ C) :
    (C * (octaveDensity D * (1 + log (log D)) + 1 / log D)) * (r * logb 2 B) +
        2 * (r : ℝ) ^ 2 * logb 2 B / subwindowLength B D +
        (r * logb 2 B) / log D ≤
      ((C + 4 * log B + 2) *
        (octaveDensity D * (1 + log (log D)) + (1 + r) / log D)) * (r * logb 2 B) := by
  have hb : 0 ≤ log (B : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hb2 : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  let x := octaveDensity D * (1 + log (log (D : ℝ)))
  have hx : 0 ≤ x := mul_nonneg (octaveDensity_nonneg D) (by linarith)
  have hcoef : C * (x * log D + 1) + 4 * log B * r + 1 ≤
      (C + 4 * log B + 2) * (x * log D + 1 + r) := by
    have h₁ := mul_nonneg hC (Nat.cast_nonneg r)
    have h₂ := mul_nonneg hb (mul_nonneg hx hlog.le)
    have h₃ := mul_nonneg hx hlog.le
    nlinarith
  calc _ ≤ (C * (x + 1 / log D)) * (r * logb 2 B) +
        (4 * log B * r / log D) * (r * logb 2 B) + (r * logb 2 B) / log D := by
          dsimp only [x]
          linarith [subwindow_word_boundary_le (r := r) hB hBD hlog]
    _ = ((C * (x * log D + 1) + 4 * log B * r + 1) / log D) *
        (r * logb 2 B) := by field_simp
    _ ≤ (((C + 4 * log B + 2) * (x * log D + 1 + r)) / log D) *
        (r * logb 2 B) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef hlog.le) (by positivity)
    _ = _ := by dsimp only [x]; field_simp; ring

/-- Long words need only nonnegative entropy, so the cutoff is uniform in the
word length chosen later. -/
theorem octave_long_word_target_nonpos {B D r : ℕ} (hB : 2 ≤ B)
    (hBD : B ^ 2 ≤ D) (hlog : 0 < log (D : ℝ))
    (hll : 0 ≤ log (log (D : ℝ))) (hℓr : subwindowLength B D ≤ r)
    {C : ℝ} (hC : 0 ≤ C) :
    (1 - (C + 4 * log B + 2) *
      (octaveDensity D * (1 + log (log D)) + (1 + r) / log D)) *
        (r * logb 2 B) ≤ 0 := by
  have hb : 0 ≤ log (B : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
  have hb2 : 0 ≤ logb 2 (B : ℝ) :=
    (logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))).le
  have hhalf := half_log_le_subwindowLength_log hB hBD
  have hlen := mul_le_mul_of_nonneg_right (show (subwindowLength B D : ℝ) ≤ r by
    exact_mod_cast hℓr) hb
  have hnum : log (D : ℝ) ≤ (C + 4 * log B + 2) * (1 + r) := by
    have hCr := mul_nonneg hC (Nat.cast_nonneg r)
    nlinarith
  have hratio : 1 ≤ (C + 4 * log B + 2) * (1 + r) / log D := by
    rw [le_div_iff₀ hlog]
    simpa only [one_mul] using hnum
  have hextra := mul_nonneg (show 0 ≤ C + 4 * log B + 2 by positivity)
    (mul_nonneg (octaveDensity_nonneg D) (show 0 ≤ 1 + log (log (D : ℝ)) by linarith))
  have htarget : 1 - (C + 4 * log B + 2) *
      (octaveDensity D * (1 + log (log D)) + (1 + r) / log D) ≤ 0 := by
    rw [mul_add, ← mul_div_assoc]
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg htarget (by positivity)

/-- The octave estimate in bits, with all uniform quantifiers explicit. -/
theorem octave_tomography_bits {B : ℕ} (hB : 2 ≤ B) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      2 ≤ D ∧ 1 ≤ subwindowLength B D ∧ 0 < octaveSize B D ∧
      ∀ f : ℕ → ℤ, IsCompletelyAdditive f → PrimeBound f M →
        HasDivergentActivePrimes f → ∀ r : ℕ, 1 ≤ r → ∀ᶠ N : ℝ in atTop,
        (1 - C * (octaveDensity D * (1 + log (log D)) + (1 + r) / log D)) *
            (r * logb 2 B) ≤
          ∑ d : Fin D, octaveFinWeight B D d *
            blockEntropy B r (dyadicFreq B r (additiveSeries B f) (N / (d.val + 1 : ℕ))) := by
  obtain ⟨C, hC, hlong⟩ := exists_octave_weighted_long_entropy hB hM
  have hb : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < B))
  have hb2 : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  refine ⟨C + 4 * log B + 2, by positivity, ?_⟩
  filter_upwards [hlong, eventually_ge_atTop (B ^ 2),
    tendsto_log_natCast_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_natCast_atTop).eventually_ge_atTop 0]
    with D hD hBD hlog hll
  obtain ⟨hD, hℓ, hT, hlongD⟩ := hD
  have hw := octaveFinWeight_nonneg B D
  have hsum := sum_octaveFinWeight hT
  have hlogpos : 0 < log (D : ℝ) := by linarith
  refine ⟨hD, hℓ, hT, ?_⟩
  intro f hf hfM hactive r hr
  by_cases hrℓ : r ≤ subwindowLength B D
  · have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hε : 0 < (r * logb 2 B) / log (D : ℝ) := by positivity
    have hshort := eventually_weighted_entropy_transfer hB (by omega) hrℓ
      (additiveSeries B f) (octaveFinWeight B D) hw hsum
      (C * (octaveDensity D * (1 + log (log D)) + 1 / log D))
      (hlongD f hf hfM hactive) hε
    filter_upwards [hshort] with N hN
    have hloss := octave_total_word_loss_le (r := r) hB hBD hlogpos hll hC.le
    nlinarith only [hN, hloss]
  · exact (eventually_weighted_entropy_nonneg (by omega : 0 < B)
      (additiveSeries B f) r (octaveFinWeight B D) hw).mono
        (fun _ hn => (octave_long_word_target_nonpos hB hBD hlogpos hll
          (by omega : subwindowLength B D ≤ r) hC.le).trans hn)

/-- **Addendum Theorem.** The fixed weights on `D/2 < d ≤ D` have mass
one and each is at least `1/(4D)`. The constant and cutoff depend only on
`B,M`; the sample threshold may depend on the subsequently chosen `f,D,r`.
The density is the exact full-period density from `octaveDensity`.
-/
theorem octave_tomography {B : ℕ} (hB : 2 ≤ B) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop,
      1 ≤ D ∧
      (∀ d ∈ Ioc (D / 2) D, 0 ≤ octaveWeight B D d) ∧
      (∀ d ∈ Ioc (D / 2) D, 1 / (4 * (D : ℝ)) ≤ octaveWeight B D d) ∧
      (∑ d ∈ Ioc (D / 2) D, octaveWeight B D d = 1) ∧
      ∀ f : ℕ → ℤ, IsCompletelyAdditive f → PrimeBound f M →
        HasDivergentActivePrimes f → ∀ r : ℕ, 1 ≤ r → ∀ᶠ N : ℝ in atTop,
        1 - C * (octaveDensity D * (1 + log (log D)) + (1 + r) / log D) ≤
          ∑ d ∈ Ioc (D / 2) D, octaveWeight B D d *
            (blockEntropy B r (dyadicFreq B r (additiveSeries B f) (N / d)) /
              (r * logb 2 B)) := by
  obtain ⟨C, hC, hbound⟩ := octave_tomography_bits hB hM
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with D hD
  obtain ⟨hD, hℓ, hT, hboundD⟩ := hD
  refine ⟨by omega, (fun d _ => octaveWeight_nonneg B D d),
    (fun _ hd => octaveWeight_lower hD hℓ hd), sum_octaveWeight hT, ?_⟩
  intro f hf hfM hactive r hr
  have hb : 0 < logb 2 (B : ℝ) :=
    logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < B))
  have hcap : 0 < (r : ℝ) * logb 2 B :=
    mul_pos (by exact_mod_cast (by omega : 0 < r)) hb
  filter_upwards [hboundD f hf hfM hactive r hr] with N hN
  rw [sum_octaveFinWeight_mul B D
    (fun d => blockEntropy B r (dyadicFreq B r (additiveSeries B f) (N / d)))] at hN
  rw [show (∑ d ∈ Ioc (D / 2) D, octaveWeight B D d *
      (blockEntropy B r (dyadicFreq B r (additiveSeries B f) (N / d)) /
        (r * logb 2 B))) =
      (∑ d ∈ Ioc (D / 2) D, octaveWeight B D d *
        blockEntropy B r (dyadicFreq B r (additiveSeries B f) (N / d))) /
          (r * logb 2 B) by simp only [mul_div_assoc, sum_div]]
  exact (le_div_iff₀ hcap).mpr hN

end LambertDigits.Averages
