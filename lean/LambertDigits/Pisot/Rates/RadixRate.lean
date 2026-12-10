import LambertDigits.Pisot.Rates.RadixDigits
import LambertDigits.Rates.Pisot.ScalarWordRate

/-! # The uniform Pisot word rate after the original radix point

`thm:rate-pisot`: the existing arithmetic and entropy estimate is
transferred to the literal digits and to one common scale threshold.
-/

noncomputable section
open Filter Real LambertDigits.Pisot.Geometry LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Pisot
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pisot.Rates

/-- Removal of the fixed normalizing prefix preserves the complete rate,
uniformly over all positive word lengths. -/
theorem uniform_radix_pisot_word_rate {a : ℕ} {β : ℝ}
    (d : MStarDataDiv a) (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (radixDigit β (betaSeries β d.coeff)) r Y w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (activeNu d Y)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (radixDigit β (betaSeries β d.coeff)) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (prefixNu d.P₀ N) + 5 / sqrt N) := by
  obtain ⟨C, hC, hreal, _⟩ := uniform_normalized_pisot_word_rate d hβ hq
  let M := normalizationExponent β (betaSeries β d.coeff)
  have hC' : 0 < C + 4 * (M : ℝ) := by positivity
  have hr : ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
      |wordFrequency (radixDigit β (betaSeries β d.coeff)) r Y w -
        (parryMeasure β).real (greedyCylinder β r w)| ≤
        (C + 4 * (M : ℝ)) * pisotWordRate (activeNu d Y) := by
    filter_upwards [hreal, floor_rounding_le_wordRate d.active_divergence,
      (activeNu_tendsto d).eventually_ge_atTop (exp 1),
      eventually_ge_atTop (2 : ℝ)] with Y hY hround hν hY2
    intro r hr w
    have hn : (0 : ℝ) < ⌊Y⌋₊ := by
      exact_mod_cast (show 0 < ⌊Y⌋₊ by
        have := (Nat.one_le_floor_iff Y).mpr (show 1 ≤ Y by linarith)
        omega)
    have hsmall : 1 / Y ≤ 2 * pisotWordRate (activeNu d Y) := by
      have hf := one_div_le_one_div_of_le hn (Nat.floor_le (by linarith : 0 ≤ Y))
      exact (hf.trans hround).trans
        (mul_le_mul_of_nonneg_left (wordRate_le_pisotWordRate hν) (by norm_num))
    have hshift : 2 * (M : ℝ) / Y ≤ 4 * (M : ℝ) * pisotWordRate (activeNu d Y) := by
      convert mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * (M : ℝ)) using 1 <;> ring
    have hd := wordFrequency_shift_abs_le
      (greedyDigit β (normalizedValue β (betaSeries β d.coeff))) M r hY2 w
    have ht := (abs_sub_le
      (wordFrequency (radixDigit β (betaSeries β d.coeff)) r Y w)
      (wordFrequency (greedyDigit β (normalizedValue β (betaSeries β d.coeff))) r Y w)
      ((parryMeasure β).real (greedyCylinder β r w))).trans
        (add_le_add hd (hY r hr w))
    exact ht.trans (by nlinarith)
  refine ⟨C + 4 * (M : ℝ), hC', hr, ?_⟩
  exact prefix_pisot_rate_of_real (radixDigit β (betaSeries β d.coeff))
    (fun r w => (parryMeasure β).real (greedyCylinder β r w))
    (parry_word_reference_bounds hβ) d.active_divergence hC'.le hr

/-- One common threshold supplies all dyadic scales and all prefixes of
length at least its square, for every admissible normalizing exponent. -/
theorem common_threshold_radix_pisot_word_rate {a : ℕ} {β : ℝ}
    (d : MStarDataDiv a) (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 3 ≤ Y₀ ∧
      ∀ M : ℕ, |betaSeries β d.coeff| < β ^ M →
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (fun n => greedyDigit β (|betaSeries β d.coeff| / β ^ M)
            (n + M)) r Y w - (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (activeNu d Y)) ∧
      (∀ N : ℕ, Y₀ ^ 2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (fun n => greedyDigit β (|betaSeries β d.coeff| / β ^ M)
            (n + M)) r N w - (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (prefixNu d.P₀ N) + 5 / sqrt N) := by
  obtain ⟨C, hC, hdyadic, hprefix⟩ := uniform_radix_pisot_word_rate d hβ hq
  obtain ⟨Yd, hYd⟩ := eventually_atTop.mp hdyadic
  obtain ⟨Np, hNp⟩ := eventually_atTop.mp hprefix
  let Y₀ := max 3 (max Yd (Np : ℝ))
  have hY₀ : 3 ≤ Y₀ := le_max_left _ _
  have hYd₀ : Yd ≤ Y₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hNp₀ : (Np : ℝ) ≤ Y₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, Y₀, hC, hY₀, ?_⟩
  intro M hM
  have heq : radixDigit β (betaSeries β d.coeff) =
      fun n => greedyDigit β (|betaSeries β d.coeff| / β ^ M) (n + M) :=
    funext (radixDigit_eq_of_normalizing_power hβ.1 M hM)
  constructor
  · intro Y hY r hr w
    simpa only [← heq] using hYd Y (hYd₀.trans hY) r hr w
  · intro N hN r hr w
    have hNpN : Np ≤ N := by
      have hsquare : Y₀ ≤ Y₀ ^ 2 := by nlinarith
      exact_mod_cast hNp₀.trans (hsquare.trans hN)
    simpa only [← heq] using hNp N hNpN r hr w

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.uniform_radix_pisot_word_rate
#print axioms LambertDigits.Pisot.Rates.common_threshold_radix_pisot_word_rate
