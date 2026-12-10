import LambertDigits.Rates.Effective.MeanRealTransfer
import LambertDigits.Rates.Effective.Crossing

/-! # Effective ordinary-prefix transfer at the printed mass

`thm:rate`, `eq:rate-initial`: the logarithmic variable is exactly
`log (A(N)-1)`. A supplied crossing function produces the printed
square-scale condition by an explicit term.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Arithmetic
open scoped Classical

namespace LambertDigits.Rates.Effective
variable {a : ℕ}

/-- One unit of mass reserve and the explicit square-root Mertens
window suffice for every subscale retained in the prefix argument. -/
def prefixMassThreshold (d : MStarDataDiv a) (B : ℕ) (C mass : ℝ) : ℝ :=
  max (wordMassThreshold d B C mass) (sqrtMassWindowThreshold + 2) + 1

/-- The common relative scale threshold for the dyadic and prefix
word estimates. It is a literal term in the supplied mass crossing. -/
def wordScaleThreshold (d : MStarDataDiv a) (B : ℕ) (C mass : ℝ)
    (crossing : ℝ → ℝ) : ℝ :=
  relativeScaleThreshold crossing (prefixMassThreshold d B C mass)

/-- The rate comparison on every square-root subscale is effective
once the displayed mass threshold is attained. -/
theorem word_rate_prefix_comparison_of_mass (d : MStarDataDiv a)
    (B : ℕ) (C mass : ℝ) (n : ℕ)
    (hmass : prefixMassThreshold d B C mass ≤ activeMass d.P₀ n) :
    rateMonotonicityThreshold ≤ prefixNu d.P₀ n ∧
      ∀ Y : ℝ, sqrt n ≤ Y → Y ≤ n →
        wordMassThreshold d B C mass ≤ activeMass d.P₀ Y ∧
          wordRate (activeNu d Y) ≤ wordRate (prefixNu d.P₀ n) := by
  have hreserve : wordMassThreshold d B C mass ≤ activeMass d.P₀ n - 1 := by
    have h := le_max_left (wordMassThreshold d B C mass) (sqrtMassWindowThreshold+2)
    unfold prefixMassThreshold at hmass
    linarith
  have hwindow : sqrtMassWindowThreshold + 2 ≤ activeMass d.P₀ n - 1 := by
    have h := le_max_right (wordMassThreshold d B C mass) (sqrtMassWindowThreshold+2)
    unfold prefixMassThreshold at hmass
    linarith
  have hcrude := activeMass_nat_le d.P₀ n
  have hX : sqrtMassWindowThreshold ≤ (n : ℝ) := by linarith
  have hexp : exp (wordNuThreshold C) ≤ activeMass d.P₀ n - 1 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hreserve)
  have hlog := log_le_log (exp_pos (wordNuThreshold C)) hexp
  rw [log_exp] at hlog
  have hnu : rateMonotonicityThreshold ≤ prefixNu d.P₀ n :=
    (wordNuThreshold_ge_monotonicity C).trans hlog
  refine ⟨hnu, ?_⟩
  intro Y hY hYX
  have hsub := (activeMass_sqrt_loss_of_threshold d.P₀ hX hY hYX).1
  have hpos : 0 < activeMass d.P₀ n - 1 := by linarith [activeMass_ge_two d.P₀ n]
  have hlogY : prefixNu d.P₀ n ≤ activeNu d Y := log_le_log hpos hsub
  exact ⟨hreserve.trans hsub, wordRate_antitoneOn hnu (hnu.trans hlogY) hlogY⟩

/-- `eq:rate-initial`: the full printed ordinary-prefix bound,
uniform in every positive word length, at `v = log(A(N)-1)`.
-/
theorem prefix_word_rate_of_mass (d : MStarDataDiv a) (seq : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B) (C mass : ℝ)
    (hmean : ∀ Y : ℕ, mass ≤ lambda d Y →
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
        C * budgetWeight (nu d Y))
    (n : ℕ) (hmass : prefixMassThreshold d B C mass ≤ activeMass d.P₀ n)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
      effectiveWordConstant C * wordRate (prefixNu d.P₀ n) + 5 / sqrt n := by
  have hcomparison := word_rate_prefix_comparison_of_mass d B C mass n hmass
  have harith : arithmeticMassThreshold d B ≤ lambda d n := by
    have hword : wordMassThreshold d B C mass ≤ activeMass d.P₀ n := by
      have h := le_max_left (wordMassThreshold d B C mass) (sqrtMassWindowThreshold+2)
      unfold prefixMassThreshold at hmass
      linarith
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hword)
  have hn := (lambda_large_scale d n (mass_ge_4096 d B n harith)).1
  apply all_prefix_word_frequencies_of_dyadic seq hB (by omega)
    (mul_nonneg (effectiveWordConstant_pos C).le
      (wordRate_nonneg (rateMonotonicityThreshold_ge_one.trans hcomparison.1))) ?_ r hr w hw
  intro Y hY hYn k hk v hv
  have hlocal := hcomparison.2 Y hY hYn
  exact (real_word_rate_of_mass d seq hB hseq C mass hmean Y hlocal.1 k hk v hv).trans
    (mul_le_mul_of_nonneg_left hlocal.2 (effectiveWordConstant_pos C).le)

/-- `thm:rate`: the same explicit coefficient works for dyadic
scales beyond `Y0` and prefixes with `N ≥ Y0²`, where `Y0` is the
displayed term in the supplied mass-crossing function.
-/
theorem word_rate_of_relative_crossing (d : MStarDataDiv a) (seq : ℕ → ℕ)
    {B : ℕ} (hB : 2 ≤ B) (hseq : ∀ n, seq n < B) (C mass : ℝ)
    (hmean : ∀ Y : ℕ, mass ≤ lambda d Y →
      meanDyadicLetterDeficit seq B (ell d Y) (D d Y) Y ≤
        C * budgetWeight (nu d Y))
    {crossing : ℝ → ℝ} (hcrossing : IsMassCrossing d.P₀ crossing) :
    (∀ Y : ℝ, wordScaleThreshold d B C mass crossing ≤ Y →
      ∀ r, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |wordFrequency seq r Y w - 1 / (B : ℝ)^r| ≤
          effectiveWordConstant C * wordRate (activeNu d Y)) ∧
    (∀ n : ℕ, (wordScaleThreshold d B C mass crossing)^2 ≤ (n : ℝ) →
      ∀ r, 0 < r → ∀ w : Fin r → ℕ, (∀ j, w j < B) →
        |prefixWordFrequency seq r n w - 1 / (B : ℝ)^r| ≤
          effectiveWordConstant C * wordRate (prefixNu d.P₀ n) + 5 / sqrt n) := by
  have hword : wordMassThreshold d B C mass ≤ prefixMassThreshold d B C mass := by
    have h := le_max_left (wordMassThreshold d B C mass) (sqrtMassWindowThreshold+2)
    unfold prefixMassThreshold
    linarith
  constructor
  · intro Y hY r hr w hw
    have hm := mass_ge_of_relativeScaleThreshold hcrossing
      (prefixMassThreshold d B C mass) Y hY
    exact real_word_rate_of_mass d seq hB hseq C mass hmean Y (by linarith) r hr w hw
  · intro n hn r hr w hw
    have hthree : 3 ≤ wordScaleThreshold d B C mass crossing := le_max_left _ _
    have hscale : wordScaleThreshold d B C mass crossing ≤ (n : ℝ) := by
      nlinarith [sq_nonneg (wordScaleThreshold d B C mass crossing - 1)]
    have hm := mass_ge_of_relativeScaleThreshold hcrossing
      (prefixMassThreshold d B C mass) (n : ℝ) hscale
    exact prefix_word_rate_of_mass d seq hB hseq C mass hmean n (by linarith) r hr w hw

end LambertDigits.Rates.Effective
