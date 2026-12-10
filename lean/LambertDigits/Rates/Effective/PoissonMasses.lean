import LambertDigits.Resonance.Geometry.Converse.CoverageLocal
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit finite lower Poisson masses

`thm:rate`, condition Q5. A finite monotonicity bound
for the Stirling sequence supplies the mode estimate without choosing
an asymptotic threshold. The inherited numerical central constant is
`exp (-17) / 12`; the common mean threshold here is `144`.
-/

noncomputable section
open Finset Filter Real LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Rates.Effective

/-- The antitone Stirling sequence gives a finite factorial upper bound. -/
theorem factorial_le_exp_sqrt_core {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) ≤ exp 1 * sqrt (n : ℝ) * ((n : ℝ) / exp 1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hb := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  change Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 at hb
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hb
  have hden : 0 < sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
      (((k + 1 : ℕ) : ℝ) / exp 1) ^ (k + 1) := by positivity
  have h := (div_le_iff₀ hden).mp hb
  have hs : sqrt (2 * ((k + 1 : ℕ) : ℝ)) =
      sqrt 2 * sqrt ((k + 1 : ℕ) : ℝ) := sqrt_mul (by norm_num) _
  convert h using 1
  rw [hs]
  field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

/-- The exact correction in the existing mode lower bound is at least
`2 / 3` at every positive integer. -/
theorem poissonStirlingCorrection_lower_at {n : ℕ} (hn : 0 < n) :
    (2 / 3 : ℝ) ≤ poissonStirlingCorrection n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (2 : ℝ) ≤ sqrt (2 * Real.pi) := by
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    linarith [pi_gt_three]
  have hconstant : 2 * exp 1 ≤ 3 * sqrt (2 * Real.pi) := by
    linarith [exp_one_lt_three]
  have hfactorial := factorial_le_exp_sqrt_core hn
  have hfactorial2 := mul_le_mul_of_nonneg_left hfactorial (by norm_num : (0 : ℝ) ≤ 2)
  have hproduct := mul_le_mul_of_nonneg_right hconstant
    (show 0 ≤ sqrt (n : ℝ) * ((n : ℝ) / exp 1) ^ n by positivity)
  have hroot : sqrt (2 * Real.pi * (n : ℝ)) = sqrt (2 * Real.pi) * sqrt (n : ℝ) :=
    sqrt_mul (by positivity) _
  unfold poissonStirlingCorrection
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mpr
  rw [hroot]
  nlinarith only [hfactorial2, hproduct]

/-- `thm:rate`, Q5: a finite mode lower estimate from mean four.
-/
theorem poisson_mode_lower_at {μ : ℝ} (hμ : 4 ≤ μ) :
    (1 / 2 : ℝ) / sqrt (2 * Real.pi * μ) ≤ poissonWeight μ ⌊μ⌋₊ := by
  have hμ0 : 0 < μ := by linarith
  have hn : 0 < ⌊μ⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hcorrection := poissonStirlingCorrection_lower_at hn
  have hinv : 1 / μ ≤ (1 / 4 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hμ
  have he : (3 / 4 : ℝ) ≤ exp (-(1 / μ)) := by
    linarith [add_one_le_exp (-(1 / μ))]
  have hproduct := mul_le_mul he hcorrection (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (exp_pos (-(1 / μ))).le
  have hmode := poisson_mode_scaled_lower (by linarith : 2 ≤ μ)
  apply (div_le_iff₀ (by positivity : 0 < sqrt (2 * Real.pi * μ))).mpr
  nlinarith only [hproduct, hmode]

/-- `thm:rate`, Q5: the inherited lower and upper central masses
hold at every mean at least `144`.
-/
theorem poisson_central_mass_at {μ : ℝ} (hμ : 144 ≤ μ) (k : ℕ)
    (hlo : μ - 3 * (poissonCellHeight μ : ℝ) - 1 ≤ (k : ℝ))
    (hhi : (k : ℝ) ≤ μ + (poissonCellHeight μ : ℝ) + 1) :
    centralPoissonConstant / (poissonCellHeight μ : ℝ) ≤ poissonWeight μ k ∧
      poissonWeight μ k ≤ 1 / (poissonCellHeight μ : ℝ) :=
  poisson_central_mass_of_mode hμ (poisson_mode_lower_at (by linarith)) hlo hhi

/-- The literal integer exponent in a true arithmetic cell satisfies the
same finite Poisson bounds. -/
theorem paper_cell_poisson_mass_at {μ : ℝ} (hμ : 144 ≤ μ)
    (α b : ℝ) (vbar j q : ℤ)
    (hj : InPaperCell α μ b (poissonCellHeight μ) vbar j)
    (hqlo : b - 2 * (poissonCellHeight μ : ℝ) ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ b + (poissonCellHeight μ : ℝ)) :
    centralPoissonConstant / (poissonCellHeight μ : ℝ) ≤
        integerPoissonWeight μ (siteOffset α vbar j + q) ∧
      integerPoissonWeight μ (siteOffset α vbar j + q) ≤
        1 / (poissonCellHeight μ : ℝ) := by
  have hbounds := paper_cell_exponent_bounds hj ⟨hqlo, hqhi⟩
  have hn := paper_cell_exponent_nonneg (by linarith : 36 ≤ μ) hj ⟨hqlo, hqhi⟩
  rw [integerPoissonWeight_of_nonneg hn]
  apply poisson_central_mass_at hμ (siteOffset α vbar j + q).toNat
  · rw [int_toNat_cast_real hn]
    linarith [hbounds.1]
  · rw [int_toNat_cast_real hn]
    exact hbounds.2

/-- Uniform finite masses of every actual bottom and actual reserve. -/
theorem paper_bottom_reserve_masses_at {μ : ℝ} (hμ : 144 ≤ μ) :
    0 < poissonCellHeight μ ∧ ∀ α : ℝ, ∀ b vbar j : ℤ,
      InPaperCell α μ b (poissonCellHeight μ) vbar j →
      (∀ k L₀ i : ℕ, i ∈ range (poissonCellHeight μ / (k + L₀)) →
        (L₀ : ℝ) * (centralPoissonConstant / (poissonCellHeight μ : ℝ)) ≤
          poissonEventMass μ {n : ℕ | (n : ℤ) - siteOffset α vbar j ∈ paperBottom b k L₀ i}) ∧
      centralPoissonConstant ≤
        poissonEventMass μ {n : ℕ | (n : ℤ) - siteOffset α vbar j ∈ paperReserve b (poissonCellHeight μ)} := by
  have hμ36 : 36 ≤ μ := by linarith
  have hH := poissonCellHeight_pos_of_large hμ36
  refine ⟨hH, ?_⟩
  intro α b vbar j hj
  have hinterval (J : Finset ℤ)
      (hJ : ∀ q ∈ J, (b : ℝ) - 2 * (poissonCellHeight μ : ℝ) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ (b : ℝ) + (poissonCellHeight μ : ℝ)) :
      (J.card : ℝ) * (centralPoissonConstant / (poissonCellHeight μ : ℝ)) ≤
        poissonEventMass μ {n : ℕ | (n : ℤ) - siteOffset α vbar j ∈ J} := by
    apply poisson_height_interval_mass_lower
    · intro q hq
      exact paper_cell_exponent_nonneg hμ36 hj (hJ q hq)
    · intro q hq
      exact (paper_cell_poisson_mass_at hμ α b vbar j q hj (hJ q hq).1 (hJ q hq).2).1
  constructor
  · intro k L₀ i hi
    have h := hinterval (paperBottom b k L₀ i) (by
      intro q hq
      have hbounds := paperBottom_mem_bounds hi hq
      exact ⟨by linarith [poissonCellHeight_nonneg μ], hbounds.2⟩)
    simpa only [paperBottom_card] using h
  · have h := hinterval (paperReserve b (poissonCellHeight μ))
      (fun q hq => paperReserve_mem_bounds hq)
    rw [paperReserve_card] at h
    have hHreal : (poissonCellHeight μ : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
    simpa only [mul_div_cancel₀ _ hHreal] using h

#print axioms factorial_le_exp_sqrt_core
#print axioms poissonStirlingCorrection_lower_at
#print axioms poisson_mode_lower_at
#print axioms poisson_central_mass_at
#print axioms paper_cell_poisson_mass_at
#print axioms paper_bottom_reserve_masses_at
end LambertDigits.Rates.Effective
