import LambertDigits.Pairs.FixedGap.ErrorBudgetCore

/-! # Genuine scale estimates for the relative progression error -/
noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the square of the actual smoothing width. -/
theorem smoothingWidthSquare {u : ℝ} (hu : 0 ≤ LambertDigits.Correlation.Interface.lam u) :
    LambertDigits.Collision.L₀ u ^ 2 = sqrt (LambertDigits.Correlation.Interface.lam u) := by
  change (LambertDigits.Correlation.Interface.lam u ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = _
  rw [← rpow_natCast, ← rpow_mul hu, sqrt_eq_rpow]
  norm_num

/-- Paper: lem:sg-progressions (Lemma C.2), the fourth power of the actual smoothing width. -/
theorem smoothingWidthFourth {u : ℝ} (hu : 0 ≤ LambertDigits.Correlation.Interface.lam u) :
    LambertDigits.Collision.L₀ u ^ 4 = LambertDigits.Correlation.Interface.lam u := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, smoothingWidthSquare hu, sq_sqrt hu]

/-- Paper: lem:sg-progressions (Lemma C.2), a reciprocal polynomial lies below the actual central mass. -/
theorem centralMassReciprocalBound :
    ∀ᶠ u : ℝ in atTop, 1 / LambertDigits.Correlation.Interface.lam u ≤ centralMass u := by
  filter_upwards [centralMassScaledBounds,
    lambdaTendstoAtTop.eventually_ge_atTop (max 1 (16 * Real.pi))] with u hp hlam
  have h1 : 1 ≤ LambertDigits.Correlation.Interface.lam u := (le_max_left _ _).trans hlam
  have hpi : 16 * Real.pi ≤ LambertDigits.Correlation.Interface.lam u := (le_max_right _ _).trans hlam
  have hpos : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hcmp : 4 * sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u) ≤ LambertDigits.Correlation.Interface.lam u := by
    have hs := sq_sqrt (mul_nonneg pi_pos.le hpos.le)
    have hm := mul_le_mul_of_nonneg_right hpi hpos.le
    nlinarith [sqrt_nonneg (Real.pi * LambertDigits.Correlation.Interface.lam u)]
  apply (div_le_iff₀ hpos).mpr
  have hm := mul_le_mul_of_nonneg_right hcmp (centralMassPositive u).le
  nlinarith [hp.1]

/-- Paper: lem:sg-progressions (Lemma C.2), the Skellam kernel error is smaller than the relative target. -/
theorem skellamBudgetEventually :
    ∀ᶠ u : ℝ in atTop,
      LambertDigits.Collision.L₀ u ^ 3 / (modelMean u * sqrt (modelMean u)) ≤ centralMass u := by
  filter_upwards [centralMassScaledBounds, modelMeanDeviationEventually,
    lambdaTendstoAtTop.eventually_ge_atTop 1,
    LambertDigits.Collision.L₀_tendsto.eventually_ge_atTop (max 1 (16 * sqrt Real.pi))]
      with u hp hmean hlam hlarge
  let L := LambertDigits.Collision.L₀ u
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlarge
  have hLp : 0 < L := by linarith
  have hLlarge : 16 * sqrt Real.pi ≤ L := (le_max_right _ _).trans hlarge
  have hmu : 0 < modelMean u := by linarith [hmean.2.2]
  have hs : L ^ 2 = sqrt (LambertDigits.Correlation.Interface.lam u) := smoothingWidthSquare (by linarith)
  have hf : L ^ 4 = LambertDigits.Correlation.Interface.lam u := smoothingWidthFourth (by linarith)
  have hscaled : (1 / 4 : ℝ) ≤ sqrt Real.pi * L ^ 2 * centralMass u := by
    simpa only [sqrt_mul pi_pos.le, ← hs] using hp.1
  have hscaledL : L / 4 ≤ sqrt Real.pi * (centralMass u * L ^ 3) := by
    have hh := mul_le_mul_of_nonneg_right hscaled hLp.le
    nlinarith only [hh]
  have hpL : 4 ≤ centralMass u * L ^ 3 := by
    apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr pi_pos)).mp
    calc
      sqrt Real.pi * 4 ≤ L / 4 := by linarith
      _ ≤ _ := hscaledL
  have hmulow : L ^ 4 / 2 ≤ modelMean u := by rw [hf]; exact hmean.2.2
  have hsqrtlow : L ^ 2 / 2 ≤ sqrt (modelMean u) := by
    apply le_sqrt_of_sq_le
    have hfour : 0 ≤ L ^ 4 := pow_nonneg hLp.le _
    nlinarith [hmulow]
  have hden : L ^ 6 / 4 ≤ modelMean u * sqrt (modelMean u) := by
    calc
      _ = (L ^ 4 / 2) * (L ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul hmulow hsqrtlow (by positivity) hmu.le
  have hL6 : 0 < L ^ 6 / 4 := by positivity
  calc
    L ^ 3 / (modelMean u * sqrt (modelMean u)) ≤ L ^ 3 / (L ^ 6 / 4) :=
      div_le_div_of_nonneg_left (by positivity) hL6 hden
    _ = 4 / L ^ 3 := by field_simp <;> ring
    _ ≤ centralMass u := (div_le_iff₀ (pow_pos hLp 3)).mpr hpL

/-- Paper: lem:sg-progressions (Lemma C.2), both rounding terms are uniform in the stated polynomial modulus range. -/
theorem roundingBudgetEventually :
    ∀ᶠ u : ℝ in atTop,
      (modelPeriod u : ℝ) / u ≤ centralMass u ∧
      ∀ W : ℕ, (W : ℝ) ≤ LambertDigits.Correlation.Interface.lam u ^ 25 → (W : ℝ) / u ≤ 1 := by
  have hsmall : Tendsto (fun u : ℝ => LambertDigits.Correlation.Interface.lam u / sqrt u) atTop (𝓝 0) := by
    simpa only [pow_one, sqrt_eq_rpow] using lambdaPowerDivRpowTendsto 1 (a := 1 / 2) (by norm_num)
  have hpoly : Tendsto (fun u : ℝ => LambertDigits.Correlation.Interface.lam u ^ 25 / u) atTop (𝓝 0) := by
    simpa only [rpow_one] using lambdaPowerDivRpowTendsto 25 (a := 1) (by norm_num)
  filter_upwards [centralMassReciprocalBound, modelPeriodEventuallyBounded (1 / 2) (by norm_num),
    hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hpoly.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ), lambdaTendstoAtTop.eventually_gt_atTop 0]
      with u hp hQ hs hpoly hu hlam
  constructor
  · calc
      _ ≤ sqrt u / u := div_le_div_of_nonneg_right (by simpa only [sqrt_eq_rpow] using hQ) hu.le
      _ = 1 / sqrt u := by rw [sqrt_div_self']
      _ ≤ 1 / LambertDigits.Correlation.Interface.lam u := by
        apply one_div_le_one_div_of_le hlam
        exact (div_le_iff₀ (sqrt_pos.mpr hu)).mp hs |>.trans_eq (one_mul _)
      _ ≤ _ := hp
  · intro W hW
    exact (div_le_div_of_nonneg_right hW hu.le).trans hpoly

end LambertDigits.Pairs.FixedGap
#print axioms LambertDigits.Pairs.FixedGap.centralMassReciprocalBound
#print axioms LambertDigits.Pairs.FixedGap.skellamBudgetEventually
#print axioms LambertDigits.Pairs.FixedGap.roundingBudgetEventually
