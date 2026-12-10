import LambertDigits.Thin.ProgressionMean
import LambertDigits.Thin.Window
import LambertDigits.Thin.DisksParameter

/-!
# Mean errors outside the slice window

All expectations are finite sums divided by the actual sample cardinality.
Infinite series sums are interchanged with the finite sum only after their
absolute summability has been proved.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

theorem coefficientPrefix_mono (c : ℕ → ℤ) {X Y : ℕ} (hXY : X ≤ Y) :
    coefficientPrefix c X ≤ coefficientPrefix c Y := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact Icc_subset_Icc_right hXY
  · intro a _ _
    exact abs_nonneg _

/-- The mean difference at one positive position. -/
theorem thin_progression_difference_mean_le {c : ℕ → ℤ} (hc : IsThin c)
    {n T p : ℕ} (hn : 0 < n) (hT : 0 < T) (hp : 2 ≤ p) (M : ℕ) :
    (∑ t ∈ nonMultipleSample p T,
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℤ) : ℝ)|) /
        (nonMultipleSample p T).card ≤
      3 * reciprocalCoeffMass c * n +
        (2 / (T : ℝ)) * coefficientPrefix c (n + T * M) := by
  let s := nonMultipleSample p T
  have hs0 : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_ne_zero.mpr (nonMultipleSample_nonempty hp hT))
  have hpoint (t : ℤ) (_ : t ∈ s) :
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℤ) : ℝ)| ≤
      |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| +
        |(LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℝ)| := by
    simpa only [Int.cast_sub, Real.norm_eq_abs] using norm_sub_le
      (LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ) (LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℝ)
  have hmean := thin_progression_abs_mean_le hc hn hT hp M
  have hsingle := abs_fullDivisorSum_le_mass_mul hc n
  change (∑ t ∈ s, |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
    LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℤ) : ℝ)|) / (s.card : ℝ) ≤ _
  calc
    _ ≤ (∑ t ∈ s, (|(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| +
        |(LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℝ)|)) / s.card :=
      div_le_div_of_nonneg_right (sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| +
        (∑ t ∈ s, |(LambertDigits.Pisot.Geometry.fullDivisorSum c (n + t.toNat * M) : ℝ)|) / s.card := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hs0]
    _ ≤ _ := by linarith

private theorem slice_small_endpoint_error_le_one {c : ℕ → ℤ}
    {n I T M : ℕ} (hI : 1 ≤ I) (hT : 0 < T)
    (hn : n + T * M ≤ 3 * T * M)
    (hprefix : coefficientPrefix c (3 * T * M) ≤ (T : ℝ) / (128 * I)) :
    (2 / (T : ℝ)) * coefficientPrefix c (n + T * M) ≤ 1 := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hIR : (2 : ℝ) ≤ 128 * (I : ℝ) := by exact_mod_cast (by omega : 2 ≤ 128 * I)
  have hc : coefficientPrefix c (n + T * M) ≤ (T : ℝ) / 2 :=
    ((coefficientPrefix_mono c hn).trans hprefix).trans
      (div_le_div_of_nonneg_left hTR.le (by norm_num) hIR)
  calc
    _ = (2 * coefficientPrefix c (n + T * M)) / T := by ring
    _ ≤ (T : ℝ) / T := div_le_div_of_nonneg_right (by linarith) hTR.le
    _ = 1 := div_self hTR.ne'

/-- The global linear expectation majorant used in the paper, without
any boundedness assumption on the individual coefficients. -/
theorem slice_difference_mean_le_linear {c : ℕ → ℤ} (hc : IsThin c)
    {N m M I T p : ℕ} (hNm : N ≤ m) (hmM : m ≤ M)
    (hM : 1 ≤ M) (hI : 1 ≤ I) (hT : 128 * I ≤ T) (hp : 2 ≤ p)
    (hprefix : coefficientPrefix c (3 * T * M) ≤ (T : ℝ) / (128 * I))
    {i : ℕ} (hi : 1 ≤ i) :
    (∑ t ∈ nonMultipleSample p T,
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i) -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + t.toNat * M) : ℤ) : ℝ)|) /
        (nonMultipleSample p T).card ≤
      (9 * reciprocalCoeffMass c + 1) * ((m : ℝ) + i) := by
  have hT0 : 0 < T := by nlinarith
  have hT1 : 1 ≤ T := by omega
  have hMTM : M ≤ T * M := by nlinarith
  have hni : N + i ≤ m + i := by omega
  have hmean := thin_progression_difference_mean_le hc (by omega : 0 < N + i) hT0 hp M
  have heta := reciprocalCoeffMass_nonneg c
  by_cases hiTM : i ≤ T * M
  · have hsmall : N + i + T * M ≤ 3 * T * M := by nlinarith
    have hR := slice_small_endpoint_error_le_one hI hT0 hsmall hprefix
    have hniR : (N : ℝ) + i ≤ (m : ℝ) + i := by exact_mod_cast hni
    have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
    push_cast at hmean ⊢
    nlinarith [mul_nonneg heta (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg heta (Nat.cast_nonneg (α := ℝ) i)]
  · have hendpoint : N + i + T * M ≤ 3 * i := by nlinarith
    have hpre : coefficientPrefix c (N + i + T * M) ≤
        3 * reciprocalCoeffMass c * i := by
      calc
        _ ≤ reciprocalCoeffMass c * (N + i + T * M : ℕ) := coefficientPrefix_le_mass_mul hc _
        _ ≤ reciprocalCoeffMass c * (3 * i : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hendpoint) heta
        _ = _ := by push_cast; ring
    have hT2 : (2 : ℝ) / T ≤ 2 := by
      apply (div_le_iff₀ (by exact_mod_cast hT0 : (0 : ℝ) < T)).mpr
      have htR : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    have hR : (2 / (T : ℝ)) * coefficientPrefix c (N + i + T * M) ≤
        6 * reciprocalCoeffMass c * i := by
      calc
        _ ≤ 2 * coefficientPrefix c (N + i + T * M) :=
          mul_le_mul_of_nonneg_right hT2 (coefficientPrefix_nonneg c _)
        _ ≤ 2 * (3 * reciprocalCoeffMass c * i) := mul_le_mul_of_nonneg_left hpre (by norm_num)
        _ = _ := by ring
    have hniR : (N : ℝ) + i ≤ (m : ℝ) + i := by exact_mod_cast hni
    have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
    push_cast at hmean ⊢
    nlinarith [mul_nonneg heta (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg heta (Nat.cast_nonneg (α := ℝ) i)]

/-- Summability of the linear geometric majorant beyond the window. -/
theorem summable_linear_tail {B : ℕ} (hB : 2 ≤ B) (m I : ℕ) :
    Summable (fun j : ℕ => ((m : ℝ) + I + j + 1) / (B : ℝ) ^ (I + j + 1)) := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hs : Summable (fun j : ℕ => (((m + I : ℕ) : ℝ) + j + 1) / (B : ℝ) ^ (j + 1)) := by
    apply (hasSum_linear_half_window (m + I)).summable.of_nonneg_of_le
    · intro j
      positivity
    · intro j
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.pow_le_pow_left hB (j + 1)
  apply (hs.div_const ((B : ℝ) ^ I)).congr
  intro j
  rw [show I + j + 1 = I + (j + 1) by omega, pow_add]
  push_cast
  ring

/-- The exact geometric window bound with endpoint error +2. -/
theorem tsum_linear_tail_le {B : ℕ} (hB : 2 ≤ B) (m I : ℕ) :
    (∑' j : ℕ, ((m : ℝ) + I + j + 1) / (B : ℝ) ^ (I + j + 1)) ≤
      ((m : ℝ) + I + 2) / (B : ℝ) ^ I := by
  have hmajor : ∀ j : ℕ, ((m : ℝ) + I + j + 1) / (B : ℝ) ^ (I + j + 1) ≤
      ((((m + I : ℕ) : ℝ) + j + 1) / (2 : ℝ) ^ (j + 1)) / (B : ℝ) ^ I := by
    intro j
    rw [show I + j + 1 = I + (j + 1) by omega, pow_add]
    have h : (((m + I : ℕ) : ℝ) + j + 1) / (B : ℝ) ^ (j + 1) ≤
        (((m + I : ℕ) : ℝ) + j + 1) / (2 : ℝ) ^ (j + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.pow_le_pow_left hB (j + 1)
    have hd := div_le_div_of_nonneg_right h (show 0 ≤ (B : ℝ) ^ I by positivity)
    calc
      _ = (((m + I : ℕ) : ℝ) + j + 1) / (B : ℝ) ^ (j + 1) / (B : ℝ) ^ I := by
        push_cast
        ring
      _ ≤ _ := hd
  calc
    _ ≤ ∑' j : ℕ, ((((m + I : ℕ) : ℝ) + j + 1) / (2 : ℝ) ^ (j + 1)) / (B : ℝ) ^ I :=
      (summable_linear_tail hB m I).tsum_le_tsum hmajor
        ((hasSum_linear_half_window (m + I)).summable.div_const _)
    _ = _ := by rw [tsum_div_const, (hasSum_linear_half_window (m + I)).tsum_eq]; push_cast; rfl

end LambertDigits.Thin
