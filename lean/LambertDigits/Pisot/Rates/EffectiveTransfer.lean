import LambertDigits.Rates.Effective.MeanRealTransfer
import LambertDigits.Rates.Effective.Crossing
import LambertDigits.Rates.Pisot.RateTransfer

/-! # Explicit real and prefix transfer for the Pisot rate

`thm:rate-pisot`: the common mass threshold and relative scale
are literal terms. Every reference word mass remains arbitrary in `[0,1]`.
-/

noncomputable section
open Real LambertDigits.Normality.Divergence LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- The reserve needed for natural-to-real rounding. -/
def pisotRealMassThreshold (mass : ℝ) : ℝ :=
  max mass (max 4 (exp (exp 1)))

/-- One mass unit, the finite square-root window and the exact Pisot
monotonicity cutoff suffice for the prefix comparison. -/
def pisotPrefixMassThreshold (mass : ℝ) : ℝ :=
  max 3 (max mass (max (exp (exp (2 / budgetExponent)))
    (sqrtMassWindowThreshold + 2))) + 1

/-- Natural scales give all real scales at the same actual mass,
with a fixed additive cost of two in the coefficient. -/
theorem real_pisot_word_rate_of_mass (seq : ℕ → ℕ)
    (reference : ∀ r : ℕ, (Fin r → ℕ) → ℝ) (P : Set ℕ)
    (C mass : ℝ)
    (hnat : ∀ n : ℕ, mass ≤ activeMass P n → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
      |wordFrequency seq r n w - reference r w| ≤ C * pisotWordRate (log (activeMass P n)))
    (Y : ℝ) (hmass : pisotRealMassThreshold mass ≤ activeMass P Y)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) :
    |wordFrequency seq r Y w - reference r w| ≤
      (C + 2) * pisotWordRate (log (activeMass P Y)) := by
  have hfloor : pisotRealMassThreshold mass ≤ activeMass P (⌊Y⌋₊ : ℝ) := by
    rwa [activeMass_natFloor]
  have hfour : 4 ≤ activeMass P (⌊Y⌋₊ : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hfloor)
  have hcrude := activeMass_nat_le P ⌊Y⌋₊
  have hn : 1 ≤ ⌊Y⌋₊ := by
    have hh : (1 : ℝ) ≤ ⌊Y⌋₊ := by linarith
    exact_mod_cast hh
  have hY : 1 ≤ Y := (Nat.one_le_floor_iff Y).mp hn
  have hν : exp 1 ≤ log (activeMass P Y) := by
    have he : exp (exp 1) ≤ activeMass P Y :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hmass)
    simpa only [log_exp] using log_le_log (exp_pos _) he
  have hlocal := hnat ⌊Y⌋₊ ((le_max_left _ _).trans hfloor) r hr w
  rw [activeMass_natFloor] at hlocal
  have hround := (floor_rounding_le_wordRate_at P hY hν).trans
    (mul_le_mul_of_nonneg_left (wordRate_le_pisotWordRate hν) (by norm_num))
  have ht := (abs_sub_le (wordFrequency seq r Y w)
    (wordFrequency seq r (⌊Y⌋₊ : ℝ) w) (reference r w)).trans
      (add_le_add (wordFrequency_natFloor_abs_le seq r hY w) hlocal)
  nlinarith

/-- The true prefix logarithmic mass is below every retained dyadic
mass, with an explicit one-unit reserve. -/
theorem pisot_prefix_comparison_of_mass (P : Set ℕ) (mass : ℝ) (n : ℕ)
    (hmass : pisotPrefixMassThreshold mass ≤ activeMass P n) :
    1 ≤ n ∧ exp (2 / budgetExponent) ≤ prefixNu P n ∧
      ∀ Y : ℝ, sqrt n ≤ Y → Y ≤ n →
        mass ≤ activeMass P Y ∧
          pisotWordRate (log (activeMass P Y)) ≤ pisotWordRate (prefixNu P n) := by
  have hreserve : mass ≤ activeMass P n - 1 := by
    have hh : mass ≤ max 3 (max mass (max (exp (exp (2 / budgetExponent)))
        (sqrtMassWindowThreshold + 2))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    unfold pisotPrefixMassThreshold at hmass
    linarith
  have hwindow : sqrtMassWindowThreshold + 2 ≤ activeMass P n - 1 := by
    have hh : sqrtMassWindowThreshold + 2 ≤
        max 3 (max mass (max (exp (exp (2 / budgetExponent)))
          (sqrtMassWindowThreshold + 2))) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    unfold pisotPrefixMassThreshold at hmass
    linarith
  have hexp : exp (exp (2 / budgetExponent)) ≤ activeMass P n - 1 := by
    have hh : exp (exp (2 / budgetExponent)) ≤
        max 3 (max mass (max (exp (exp (2 / budgetExponent)))
          (sqrtMassWindowThreshold + 2))) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    unfold pisotPrefixMassThreshold at hmass
    linarith
  have hfour : 4 ≤ activeMass P n := by
    have hh := le_max_left (3 : ℝ) (max mass (max (exp (exp (2 / budgetExponent)))
      (sqrtMassWindowThreshold + 2)))
    unfold pisotPrefixMassThreshold at hmass
    linarith
  have hcrude := activeMass_nat_le P n
  have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hX : sqrtMassWindowThreshold ≤ (n : ℝ) := by linarith
  have hlog := log_le_log (exp_pos (exp (2 / budgetExponent))) hexp
  rw [log_exp] at hlog
  refine ⟨hn, hlog, ?_⟩
  intro Y hY hYX
  have hsub := (activeMass_sqrt_loss_of_threshold P hX hY hYX).1
  have hpos : 0 < activeMass P n - 1 := by linarith [activeMass_ge_two P n]
  have hlogY : prefixNu P n ≤ log (activeMass P Y) := log_le_log hpos hsub
  exact ⟨hreserve.trans hsub, pisotWordRate_antitoneOn hlog (hlog.trans hlogY) hlogY⟩

/-- The prefix discrepancy has the printed remainder `5/sqrt n`, with
the same explicit leading coefficient as the real-scale estimate. -/
theorem prefix_pisot_word_rate_of_mass (seq : ℕ → ℕ)
    (reference : ∀ r : ℕ, (Fin r → ℕ) → ℝ)
    (hreference : ∀ r w, 0 ≤ reference r w ∧ reference r w ≤ 1)
    (P : Set ℕ) {C mass : ℝ} (hC : 0 ≤ C)
    (hreal : ∀ Y : ℝ, mass ≤ activeMass P Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
      |wordFrequency seq r Y w - reference r w| ≤ C * pisotWordRate (log (activeMass P Y)))
    (n : ℕ) (hmass : pisotPrefixMassThreshold mass ≤ activeMass P n)
    (r : ℕ) (hr : 0 < r) (w : Fin r → ℕ) :
    |prefixWordFrequency seq r n w - reference r w| ≤
      C * pisotWordRate (prefixNu P n) + 5 / sqrt n := by
  obtain ⟨hn, hν, hcomparison⟩ := pisot_prefix_comparison_of_mass P mass n hmass
  have hν1 : 1 ≤ prefixNu P n :=
    (one_le_exp (div_nonneg (by norm_num) budgetExponent_pos.le)).trans hν
  apply prefixWordFrequency_bound_of_reference seq hn w (hreference r w)
    (mul_nonneg hC (pisotWordRate_nonneg hν1))
  intro Y hY hYn
  have hh := hcomparison Y hY hYn
  exact (hreal Y hh.1 r hr w).trans (mul_le_mul_of_nonneg_left hh.2 hC)

/-- The supplied mass crossing produces a single explicit scale for
the dyadic and prefix conclusions, with the printed square condition. -/
theorem pisot_word_rate_of_relative_crossing (seq : ℕ → ℕ)
    (reference : ∀ r : ℕ, (Fin r → ℕ) → ℝ)
    (hreference : ∀ r w, 0 ≤ reference r w ∧ reference r w ≤ 1)
    (P : Set ℕ) {C mass : ℝ} (hC : 0 ≤ C)
    (hreal : ∀ Y : ℝ, mass ≤ activeMass P Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
      |wordFrequency seq r Y w - reference r w| ≤ C * pisotWordRate (log (activeMass P Y)))
    {crossing : ℝ → ℝ} (hcrossing : IsMassCrossing P crossing) :
    (∀ Y : ℝ, relativeScaleThreshold crossing (pisotPrefixMassThreshold mass) ≤ Y →
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency seq r Y w - reference r w| ≤ C * pisotWordRate (log (activeMass P Y))) ∧
    (∀ n : ℕ, (relativeScaleThreshold crossing (pisotPrefixMassThreshold mass)) ^ 2 ≤ (n : ℝ) →
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency seq r n w - reference r w| ≤
          C * pisotWordRate (prefixNu P n) + 5 / sqrt n) := by
  have hmassle : mass ≤ pisotPrefixMassThreshold mass := by
    have hh : mass ≤ max 3 (max mass (max (exp (exp (2 / budgetExponent)))
        (sqrtMassWindowThreshold + 2))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    unfold pisotPrefixMassThreshold
    linarith
  constructor
  · intro Y hY r hr w
    have hm := mass_ge_of_relativeScaleThreshold hcrossing
      (pisotPrefixMassThreshold mass) Y hY
    exact hreal Y (by linarith) r hr w
  · intro n hn r hr w
    have hthree : 3 ≤ relativeScaleThreshold crossing (pisotPrefixMassThreshold mass) :=
      le_max_left _ _
    have hscale : relativeScaleThreshold crossing (pisotPrefixMassThreshold mass) ≤ (n : ℝ) := by
      nlinarith [sq_nonneg (relativeScaleThreshold crossing (pisotPrefixMassThreshold mass) - 1)]
    have hm := mass_ge_of_relativeScaleThreshold hcrossing
      (pisotPrefixMassThreshold mass) (n : ℝ) hscale
    exact prefix_pisot_word_rate_of_mass seq reference hreference P hC hreal n
      (by linarith) r hr w

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.real_pisot_word_rate_of_mass
#print axioms LambertDigits.Pisot.Rates.pisot_prefix_comparison_of_mass
#print axioms LambertDigits.Pisot.Rates.prefix_pisot_word_rate_of_mass
#print axioms LambertDigits.Pisot.Rates.pisot_word_rate_of_relative_crossing
