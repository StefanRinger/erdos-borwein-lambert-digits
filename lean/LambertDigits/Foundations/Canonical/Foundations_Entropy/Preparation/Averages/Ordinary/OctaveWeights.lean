import LambertDigits.Arithmetic.Model.DivisorDensityBasis.DensityBasic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.SubsetIndices
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.CornerBudget
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.WeightedReduction

/-!
# The octave corner count, weights, and exact remainder average

All weights depend only on the base and the divisor parameter. The lower
weight bound is obtained before the arithmetic function and word length.
-/

open Finset Real
open Classical

namespace LambertDigits.Averages

/-- The exact number of corners in the selected octave. -/
def octaveSize (B D : ℕ) : ℕ :=
  subsetCornerCount (octaveFamily D) (D ^ 3) (subwindowLength B D)

/-- Exact count by positive natural divisors. -/
theorem octaveSize_eq_sum (B D : ℕ) :
    octaveSize B D = ∑ d ∈ Ioc (D / 2) D,
      subwindowBlockCount (D ^ 3) (subwindowLength B D) d := by
  rw [octaveSize, subsetCornerCount_eq_sum, sum_octaveFamily]

/-- Every positive divisor at most D contributes at least half a square of digits. -/
theorem octave_block_lower {B D d : ℕ} (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hd : 0 < d) (hdD : d ≤ D) :
    (D : ℝ) ^ 2 / 2 ≤
      (subwindowBlockCount (D ^ 3) (subwindowLength B D) d : ℝ) *
        subwindowLength B D := by
  have hround := blockCount_rounding_lower (D ^ 3) hd hℓ
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdDr : (d : ℝ) ≤ D := by exact_mod_cast hdD
  have hlen : (subwindowLength B D : ℝ) ≤ D := by
    exact_mod_cast subwindowLength_le B D
  have hquot : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 3 / d := by
    rw [le_div_iff₀ hdr]
    nlinarith [mul_le_mul_of_nonneg_left hdDr (sq_nonneg (D : ℝ))]
  simp only [Nat.cast_pow] at hround
  change _ ≤ (D ^ 3 / (d * subwindowLength B D) : ℕ) * (subwindowLength B D : ℝ)
  nlinarith

/-- Every divisor in the octave contributes at most twice a square of digits. -/
theorem octave_block_upper {B D d : ℕ} (hD : 0 < D) (hd : D / 2 < d) :
    (subwindowBlockCount (D ^ 3) (subwindowLength B D) d : ℝ) *
        subwindowLength B D ≤ 2 * (D : ℝ) ^ 2 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDd : (D : ℝ) ≤ 2 * d := by exact_mod_cast (show D ≤ 2 * d by omega)
  have hmul : (D ^ 3 / (d * subwindowLength B D) : ℕ) *
      ((d : ℝ) * subwindowLength B D) ≤ (D : ℝ) ^ 3 := by
    exact_mod_cast Nat.div_mul_le_self (D ^ 3) (d * subwindowLength B D)
  have hcmp := mul_le_mul_of_nonneg_right hDd
    (show 0 ≤ (D ^ 3 / (d * subwindowLength B D) : ℕ) *
      (subwindowLength B D : ℝ) by positivity)
  apply (mul_le_mul_iff_right₀ hDr).mp
  dsimp only [subwindowBlockCount]
  nlinarith

/-- The octave retains a positive fraction of the original digit budget. -/
theorem octaveSize_mul_length_lower {B D : ℕ} (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) :
    (D : ℝ) ^ 3 / 4 ≤ (octaveSize B D : ℝ) * subwindowLength B D := by
  have hsum := sum_le_sum (s := octaveFamily D)
    (fun d _ => octave_block_lower hD hℓ (Nat.succ_pos d.val) d.isLt)
  have hc : D ≤ 2 * (octaveFamily D).card := by rw [card_octaveFamily]; omega
  have hcr : (D : ℝ) ≤ 2 * (octaveFamily D).card := by exact_mod_cast hc
  have hprod := mul_le_mul_of_nonneg_right hcr (sq_nonneg (D : ℝ))
  simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum,
    ← subsetCornerCount_eq_sum] at hsum
  change _ ≤ (octaveSize B D : ℝ) * subwindowLength B D at hsum
  nlinarith

/-- A uniform upper bound on the octave digit budget. -/
theorem octaveSize_mul_length_upper {B D : ℕ} (hD : 0 < D) :
    (octaveSize B D : ℝ) * subwindowLength B D ≤ 2 * (D : ℝ) ^ 3 := by
  have hsum := sum_le_sum (s := octaveFamily D) (fun d hd =>
    octave_block_upper (B := B) hD ((mem_octaveFamily d).mp hd))
  have hc : (octaveFamily D).card ≤ D := by rw [card_octaveFamily]; omega
  have hcr : ((octaveFamily D).card : ℝ) ≤ D := by exact_mod_cast hc
  have hprod := mul_le_mul_of_nonneg_right hcr (sq_nonneg (D : ℝ))
  simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum,
    ← subsetCornerCount_eq_sum] at hsum
  change (octaveSize B D : ℝ) * subwindowLength B D ≤ _ at hsum
  nlinarith

/-- The selected corner set is nonempty in the claimed range. -/
theorem octaveSize_pos {B D : ℕ} (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) : 0 < octaveSize B D := by
  have h := octaveSize_mul_length_lower hD hℓ
  have hd : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  by_contra hn
  have hz : octaveSize B D = 0 := by omega
  simp only [hz, Nat.cast_zero, zero_mul] at h
  have : (0 : ℝ) < (D : ℝ) ^ 3 / 4 := by positivity
  linarith

/-- Exact block-multiplicity weights; only their values on the octave are used. -/
noncomputable def octaveWeight (B D d : ℕ) : ℝ :=
  (subwindowBlockCount (D ^ 3) (subwindowLength B D) d : ℝ) / octaveSize B D

/-- Zero extension to the original finite divisor index, for the word-reduction API. -/
noncomputable def octaveFinWeight (B D : ℕ) (d : Fin D) : ℝ :=
  if D / 2 < d.val + 1 then octaveWeight B D (d.val + 1) else 0

/-- Every octave weight is nonnegative. -/
theorem octaveWeight_nonneg (B D d : ℕ) : 0 ≤ octaveWeight B D d := by
  unfold octaveWeight
  positivity

/-- Every zero-extended finite weight is nonnegative. -/
theorem octaveFinWeight_nonneg (B D : ℕ) (d : Fin D) : 0 ≤ octaveFinWeight B D d := by
  unfold octaveFinWeight
  split_ifs
  · exact octaveWeight_nonneg B D (d.val + 1)
  · exact le_rfl

/-- The natural octave weights have total mass exactly one. -/
theorem sum_octaveWeight {B D : ℕ} (hT : 0 < octaveSize B D) :
    ∑ d ∈ Ioc (D / 2) D, octaveWeight B D d = 1 := by
  have hT0 : (octaveSize B D : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [octaveWeight, ← sum_div, ← Nat.cast_sum, ← octaveSize_eq_sum]
  exact div_self hT0

/-- Zero extension preserves every divisor-weighted sum. -/
theorem sum_octaveFinWeight_mul (B D : ℕ) (F : ℕ → ℝ) :
    (∑ d : Fin D, octaveFinWeight B D d * F (d.val + 1)) =
      ∑ d ∈ Ioc (D / 2) D, octaveWeight B D d * F d := by
  simp only [octaveFinWeight, ite_mul, zero_mul]
  rw [← sum_filter]
  exact sum_octaveFamily D (fun d => octaveWeight B D d * F d)

/-- The zero-extended weights have total mass one. -/
theorem sum_octaveFinWeight {B D : ℕ} (hT : 0 < octaveSize B D) :
    ∑ d : Fin D, octaveFinWeight B D d = 1 := by
  simpa only [mul_one] using (sum_octaveFinWeight_mul B D (fun _ => 1)).trans
    (by simpa only [mul_one] using sum_octaveWeight hT)

/-- Every divisor in the octave has at least the required fixed mass. -/
theorem octaveWeight_lower {B D d : ℕ} (hD : 2 ≤ D)
    (hℓ : 1 ≤ subwindowLength B D) (hd : d ∈ Ioc (D / 2) D) :
    1 / (4 * (D : ℝ)) ≤ octaveWeight B D d := by
  obtain ⟨hdlo, hdhi⟩ := mem_Ioc.mp hd
  have ht := octave_block_lower hD hℓ (by omega : 0 < d) hdhi
  have hT := octaveSize_mul_length_upper (B := B) (by omega : 0 < D)
  have hlen : (0 : ℝ) < subwindowLength B D := by exact_mod_cast hℓ
  have hDr : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hTr : (0 : ℝ) < octaveSize B D := by exact_mod_cast octaveSize_pos hD hℓ
  have hmul := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * D)
  have hcount : (octaveSize B D : ℝ) ≤
      4 * D * (subwindowBlockCount (D ^ 3) (subwindowLength B D) d : ℝ) := by
    apply (mul_le_mul_iff_right₀ hlen).mp
    nlinarith
  unfold octaveWeight
  rw [div_le_div_iff₀ (by positivity) hTr]
  nlinarith

/-- Averaging over the selected corners is exactly the stated natural weight sum. -/
theorem sum_octaveWeight_mul (B D : ℕ) (F : ℕ → ℝ) :
    (∑ d ∈ Ioc (D / 2) D, octaveWeight B D d * F d) =
      (∑ c : SubsetCorner (octaveFamily D) (D ^ 3) (subwindowLength B D),
        F c.val.divisor) / octaveSize B D := by
  rw [sum_subsetCorner_divisor, sum_octaveFamily D
    (fun d => (subwindowBlockCount (D ^ 3) (subwindowLength B D) d : ℝ) * F d)]
  simp only [octaveWeight, div_mul_eq_mul_div, sum_div]

/-- The stored zero-based remainder indices are exactly the declared octave cover. -/
theorem readOffsets_octave_eq (D H s : ℕ) :
    readOffsets (octaveFamily D) H (s : ℤ) =
      (range H).filter (fun r => octaveHit D (s + (r + 1))) := by
  ext r
  rw [mem_readOffsets_iff, mem_filter, mem_range]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨d, hd, hdiv⟩
    refine ⟨d.val + 1, (mem_octaveFamily d).mp hd, d.isLt, ?_⟩
    exact_mod_cast hdiv
  · rintro ⟨d, hlo, hhi, hdiv⟩
    let e : Fin D := ⟨d - 1, by omega⟩
    have he : e.val + 1 = d := by dsimp [e]; omega
    refine ⟨e, (mem_octaveFamily e).mpr (by simpa only [he] using hlo), ?_⟩
    rw [he]
    exact_mod_cast hdiv

/-- The remainder cost averages exactly to horizon times octave density. -/
theorem average_card_readOffsets_octave (D H : ℕ) :
    (∑ s : Fin (Nat.lcmUpto D),
      ((readOffsets (octaveFamily D) H (s.val : ℤ)).card : ℝ)) /
        Nat.lcmUpto D = (H : ℝ) * octaveDensity D := by
  simp_rw [readOffsets_octave_eq]
  rw [Fin.sum_univ_eq_sum_range
    (fun s => (((range H).filter (fun r => octaveHit D (s + (r + 1)))).card : ℝ))
    (Nat.lcmUpto D)]
  exact average_card_octave_offsets D H

end LambertDigits.Averages
