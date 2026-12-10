import LambertDigits.Resonance.Geometry.Converse.ChartsWeights
import LambertDigits.Resonance.Geometry.IndependentFoundation.Resonant.PoissonBandMass

/-!
# The actual central Poisson masses in X:local

The mode lower asymptotic and exact quadratic local comparison
give the required masses. This module
substitutes the printed H=floor(sqrt(mu)) and the true exponent band.
No local central limit theorem is an assumption.
-/

noncomputable section
open Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Resonant
open scoped Topology

namespace LambertDigits.Resonance.Geometry.Converse

def centralPoissonConstant : ℝ := Real.exp (-17) / 12

theorem centralPoissonConstant_pos : 0 < centralPoissonConstant := by
  unfold centralPoissonConstant
  positivity

theorem poisson_central_band_geometry {μ : ℝ} (hμ : 144 ≤ μ) {k : ℕ}
    (hlo : μ - 3 * (poissonCellHeight μ : ℝ) - 1 ≤ (k : ℝ))
    (hhi : (k : ℝ) ≤ μ + (poissonCellHeight μ : ℝ) + 1) :
    μ / 2 ≤ (k : ℝ) ∧ μ / 2 ≤ (⌊μ⌋₊ : ℝ) ∧
      |(k : ℝ) - (⌊μ⌋₊ : ℝ)| ≤ 4 * Real.sqrt μ ∧
      (4 * Real.sqrt μ) * (4 * Real.sqrt μ + 1) / (2 * (μ / 2)) ≤ 17 := by
  have hμ₀ : 0 < μ := by linarith
  have hs₀ := Real.sqrt_nonneg μ
  have hs := Real.sq_sqrt hμ₀.le
  have hs12 : 12 ≤ Real.sqrt μ := by nlinarith
  have hH := poissonCellHeight_le_sqrt μ
  have hnlo : (⌊μ⌋₊ : ℝ) ≤ μ := Nat.floor_le hμ₀.le
  have hnhi : μ < (⌊μ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hprod := mul_nonneg (show 0 ≤ Real.sqrt μ - 12 by linarith) hs₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [show 2 * (μ / 2) = μ by ring]
    apply (div_le_iff₀ hμ₀).mpr
    nlinarith

theorem poisson_central_mass_of_mode {μ : ℝ} (hμ : 144 ≤ μ)
    (hmode : (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * μ) ≤ poissonWeight μ ⌊μ⌋₊)
    {k : ℕ}
    (hlo : μ - 3 * (poissonCellHeight μ : ℝ) - 1 ≤ (k : ℝ))
    (hhi : (k : ℝ) ≤ μ + (poissonCellHeight μ : ℝ) + 1) :
    centralPoissonConstant / (poissonCellHeight μ : ℝ) ≤ poissonWeight μ k ∧
      poissonWeight μ k ≤ 1 / (poissonCellHeight μ : ℝ) := by
  have hμ₀ : 0 < μ := by linarith
  have hs₀ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ₀
  have hs := Real.sq_sqrt hμ₀.le
  have hs12 : 12 ≤ Real.sqrt μ := by nlinarith
  have hHpos : (0 : ℝ) < poissonCellHeight μ := by
    have hn : 1 ≤ poissonCellHeight μ := Nat.le_floor
      (show ((1 : ℕ) : ℝ) ≤ Real.sqrt μ by norm_num; linarith)
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsH : Real.sqrt μ ≤ 2 * (poissonCellHeight μ : ℝ) := by
    have hf : Real.sqrt μ < (poissonCellHeight μ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨hmk, hmn, hdist, hquad⟩ := poisson_central_band_geometry hμ hlo hhi
  have hlocal := poisson_local_lower_of_distance hμ₀ (half_pos hμ₀) k ⌊μ⌋₊
    (Nat.floor_le hμ₀.le) (Nat.lt_floor_add_one μ).le hmk hmn
    (by positivity) hdist
  have he : Real.exp (-17 : ℝ) ≤ Real.exp (-((4 * Real.sqrt μ) *
      (4 * Real.sqrt μ + 1) / (2 * (μ / 2)))) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hlower := (mul_le_mul_of_nonneg_right he (poissonWeight_pos hμ₀ ⌊μ⌋₊).le).trans hlocal
  have hmode6 := (poisson_mode_half_ge_sixth hμ₀).trans hmode
  have hraw : Real.exp (-17 : ℝ) / (6 * Real.sqrt μ) ≤ poissonWeight μ k := by
    calc
      _ = Real.exp (-17 : ℝ) * (1 / (6 * Real.sqrt μ)) := by ring
      _ ≤ Real.exp (-17 : ℝ) * poissonWeight μ ⌊μ⌋₊ :=
        mul_le_mul_of_nonneg_left hmode6 (Real.exp_pos _).le
      _ ≤ _ := hlower
  constructor
  · calc
      centralPoissonConstant / (poissonCellHeight μ : ℝ) =
          (Real.exp (-17 : ℝ) / 6) / (2 * (poissonCellHeight μ : ℝ)) := by
        unfold centralPoissonConstant
        ring
      _ ≤ (Real.exp (-17 : ℝ) / 6) / Real.sqrt μ :=
        div_le_div_of_nonneg_left (by positivity) hs₀ hsH
      _ = Real.exp (-17 : ℝ) / (6 * Real.sqrt μ) := by ring
      _ ≤ _ := hraw
  · exact (poissonWeight_le_inv_sqrt (by linarith : 2 ≤ μ) k).trans
      (one_div_le_one_div_of_le hHpos (poissonCellHeight_le_sqrt μ))

/-- Uniform on the entire printed central band, with explicit constants
c=exp(-17)/12 and C=1. -/
theorem poisson_central_mass_eventually :
    ∀ᶠ μ : ℝ in atTop, ∀ k : ℕ,
      μ - 3 * (poissonCellHeight μ : ℝ) - 1 ≤ (k : ℝ) →
      (k : ℝ) ≤ μ + (poissonCellHeight μ : ℝ) + 1 →
      centralPoissonConstant / (poissonCellHeight μ : ℝ) ≤ poissonWeight μ k ∧
        poissonWeight μ k ≤ 1 / (poissonCellHeight μ : ℝ) := by
  have hm := poisson_mode_lower_eventually (ε := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hm, eventually_ge_atTop (144 : ℝ)] with μ hmode hμ
  intro k hlo hhi
  apply poisson_central_mass_of_mode hμ _ hlo hhi
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hmode

/-- X:local at the actual count q+ceil(j alpha)-vbar, uniformly for every
site in the true cell and every card in the selected/reserve height range. -/
theorem paper_cell_poisson_mass_eventually :
    ∀ᶠ μ : ℝ in atTop, ∀ α b : ℝ, ∀ vbar j q : ℤ,
      InPaperCell α μ b (poissonCellHeight μ) vbar j →
      b - 2 * (poissonCellHeight μ : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ b + (poissonCellHeight μ : ℝ) →
      centralPoissonConstant / (poissonCellHeight μ : ℝ) ≤
          integerPoissonWeight μ (siteOffset α vbar j + q) ∧
        integerPoissonWeight μ (siteOffset α vbar j + q) ≤
          1 / (poissonCellHeight μ : ℝ) := by
  filter_upwards [poisson_central_mass_eventually, eventually_ge_atTop (36 : ℝ)] with μ hmass hμ
  intro α b vbar j q hj hqlo hqhi
  have hbounds := paper_cell_exponent_bounds hj ⟨hqlo, hqhi⟩
  have hn := paper_cell_exponent_nonneg hμ hj ⟨hqlo, hqhi⟩
  rw [integerPoissonWeight_of_nonneg hn]
  apply hmass (siteOffset α vbar j + q).toNat
  · rw [int_toNat_cast_real hn]
    linarith [hbounds.1]
  · rw [int_toNat_cast_real hn]
    exact hbounds.2

#print axioms poisson_central_mass_eventually
#print axioms paper_cell_poisson_mass_eventually

end LambertDigits.Resonance.Geometry.Converse
