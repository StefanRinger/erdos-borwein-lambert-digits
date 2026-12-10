import LambertDigits.Resonance.Geometry.IndependentFoundation.Resonant.PoissonModeLower
import LambertDigits.Resonance.Geometry.IndependentFoundation.Resonant.PoissonLocalRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A genuine positive Poisson mass below the mean

The literal band mu-7*sqrt(mu) <= k <= mu-4*sqrt(mu) has at least sqrt(mu)
integer points for mu >= 1024.  The proved mode lower bound and the exact
quadratic ratio comparison give a fixed positive total mass.  No local
central limit hypothesis or assumed interval probability occurs here.
-/

namespace LambertDigits.Digits.Foundation.Resonant

open Finset Filter LambertDigits.Digits.Foundation.PoissonCells
open scoped Topology Classical

noncomputable section

def poissonLowerBand (μ : ℝ) : Finset ℕ :=
  Icc ⌈μ - 7 * Real.sqrt μ⌉₊ ⌊μ - 4 * Real.sqrt μ⌋₊

def poissonBandMassConstant : ℝ := Real.exp (-66) / 6

theorem poissonBandMassConstant_pos : 0 < poissonBandMassConstant := by
  unfold poissonBandMassConstant
  positivity

theorem poisson_lower_band_basic_bounds {μ : ℝ} (hμ : 1024 ≤ μ) :
    0 < μ ∧ 32 ≤ Real.sqrt μ ∧ 0 ≤ μ - 7 * Real.sqrt μ ∧ 0 ≤ μ - 4 * Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith
  have hs := Real.sqrt_nonneg μ
  have hsq := Real.sq_sqrt hμ0.le
  have hs32 : 32 ≤ Real.sqrt μ := by nlinarith
  have hprod := mul_nonneg (show 0 ≤ Real.sqrt μ - 7 by linarith) hs
  exact ⟨hμ0, hs32, by nlinarith, by nlinarith⟩

theorem poissonLowerBand_mem_bounds {μ : ℝ} (hμ : 1024 ≤ μ) {k : ℕ}
    (hk : k ∈ poissonLowerBand μ) :
    μ - 7 * Real.sqrt μ ≤ (k : ℝ) ∧ (k : ℝ) ≤ μ - 4 * Real.sqrt μ := by
  have hb := poisson_lower_band_basic_bounds hμ
  have hh := mem_Icc.mp hk
  exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hh.1),
    (show (k : ℝ) ≤ (⌊μ - 4 * Real.sqrt μ⌋₊ : ℝ) by exact_mod_cast hh.2).trans
      (Nat.floor_le hb.2.2.2)⟩

theorem poissonLowerBand_card_ge_sqrt {μ : ℝ} (hμ : 1024 ≤ μ) :
    Real.sqrt μ ≤ ((poissonLowerBand μ).card : ℝ) := by
  have hb := poisson_lower_band_basic_bounds hμ
  have hceil := (Nat.ceil_lt_add_one hb.2.2.1).le
  have hfloor := (Nat.lt_floor_add_one (μ - 4 * Real.sqrt μ)).le
  have hends : ⌈μ - 7 * Real.sqrt μ⌉₊ ≤ ⌊μ - 4 * Real.sqrt μ⌋₊ := by
    have hh : (⌈μ - 7 * Real.sqrt μ⌉₊ : ℝ) ≤ (⌊μ - 4 * Real.sqrt μ⌋₊ : ℝ) := by
      linarith [hb.2.1]
    exact_mod_cast hh
  unfold poissonLowerBand
  rw [Nat.card_Icc, Nat.cast_sub (show ⌈μ - 7 * Real.sqrt μ⌉₊ ≤ ⌊μ - 4 * Real.sqrt μ⌋₊ + 1 by omega)]
  push_cast
  linarith [hb.2.1]

theorem poisson_mode_half_ge_sixth {μ : ℝ} (hμ : 0 < μ) :
    1 / (6 * Real.sqrt μ) ≤ (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * μ) := by
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have ht0 : 0 < Real.sqrt (2 * Real.pi * μ) := by positivity
  have hs := Real.sq_sqrt hμ.le
  have ht := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * μ by positivity)
  have hpi : 2 * Real.pi ≤ 9 := by linarith [Real.pi_lt_four]
  have hm := mul_le_mul_of_nonneg_right hpi hμ.le
  have hroot : Real.sqrt (2 * Real.pi * μ) ≤ 3 * Real.sqrt μ := by
    nlinarith [Real.sqrt_nonneg (2 * Real.pi * μ)]
  apply (div_le_div_iff₀ (by positivity : 0 < 6 * Real.sqrt μ) ht0).mpr
  nlinarith

theorem poisson_lower_band_atom {μ : ℝ} (hμ : 1024 ≤ μ)
    (hmode : (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * μ) ≤ poissonWeight μ ⌊μ⌋₊)
    {k : ℕ} (hk : k ∈ poissonLowerBand μ) :
    poissonBandMassConstant / Real.sqrt μ ≤ poissonWeight μ k := by
  have hb := poisson_lower_band_basic_bounds hμ
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hb.1
  have hs := Real.sq_sqrt hb.1.le
  have hkB := poissonLowerBand_mem_bounds hμ hk
  have hnlo := Nat.floor_le hb.1.le
  have hnhi := (Nat.lt_floor_add_one μ).le
  have hprod := mul_nonneg (show 0 ≤ Real.sqrt μ - 14 by linarith [hb.2.1])
    (Real.sqrt_nonneg μ)
  have hmk : μ / 2 ≤ (k : ℝ) := by nlinarith [hkB.1]
  have hmn : μ / 2 ≤ (⌊μ⌋₊ : ℝ) := by linarith
  have hd : |(k : ℝ) - (⌊μ⌋₊ : ℝ)| ≤ 8 * Real.sqrt μ := by
    rw [abs_le]
    constructor <;> linarith [hkB.1, hkB.2, hb.2.1]
  have hquadratic : (8 * Real.sqrt μ) * (8 * Real.sqrt μ + 1) / (2 * (μ / 2)) ≤ 66 := by
    rw [show 2 * (μ / 2) = μ by ring]
    apply (div_le_iff₀ hb.1).mpr
    nlinarith
  have hlocal := poisson_local_lower_of_distance hb.1 (half_pos hb.1) k ⌊μ⌋₊
    hnlo hnhi hmk hmn (by positivity) hd
  have he : Real.exp (-66 : ℝ) ≤ Real.exp (-((8 * Real.sqrt μ) *
      (8 * Real.sqrt μ + 1) / (2 * (μ / 2)))) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hlocal' := (mul_le_mul_of_nonneg_right he (poissonWeight_pos hb.1 ⌊μ⌋₊).le).trans hlocal
  calc
    _ = Real.exp (-66 : ℝ) * (1 / (6 * Real.sqrt μ)) := by unfold poissonBandMassConstant; ring
    _ ≤ Real.exp (-66 : ℝ) * poissonWeight μ ⌊μ⌋₊ :=
      mul_le_mul_of_nonneg_left ((poisson_mode_half_ge_sixth hb.1).trans hmode) (Real.exp_pos _).le
    _ ≤ _ := hlocal'

theorem poisson_lower_band_mass_of_mode {μ : ℝ} (hμ : 1024 ≤ μ)
    (hmode : (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * μ) ≤ poissonWeight μ ⌊μ⌋₊) :
    poissonBandMassConstant ≤ ∑ k ∈ poissonLowerBand μ, poissonWeight μ k := by
  have hb := poisson_lower_band_basic_bounds hμ
  have hs0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hb.1
  have hsum := sum_le_sum (fun k hk => poisson_lower_band_atom hμ hmode hk)
  simp only [sum_const, nsmul_eq_mul] at hsum
  calc
    _ = Real.sqrt μ * (poissonBandMassConstant / Real.sqrt μ) := by field_simp
    _ ≤ ((poissonLowerBand μ).card : ℝ) * (poissonBandMassConstant / Real.sqrt μ) :=
      mul_le_mul_of_nonneg_right (poissonLowerBand_card_ge_sqrt hμ)
        (div_nonneg poissonBandMassConstant_pos.le hs0.le)
    _ ≤ _ := hsum

theorem poisson_lower_band_mass_eventually :
    ∀ᶠ μ : ℝ in atTop,
      poissonBandMassConstant ≤ ∑ k ∈ poissonLowerBand μ, poissonWeight μ k := by
  have hh := poisson_mode_lower_eventually (ε := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hh, eventually_ge_atTop (1024 : ℝ)] with μ hmode hμ
  apply poisson_lower_band_mass_of_mode hμ
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hmode

theorem poisson_lower_band_mass_along {μ : ℕ → ℝ} (hμ : Tendsto μ atTop atTop) :
    ∀ᶠ N in atTop,
      poissonBandMassConstant ≤ ∑ k ∈ poissonLowerBand (μ N), poissonWeight (μ N) k :=
  hμ.eventually poisson_lower_band_mass_eventually

end
end LambertDigits.Digits.Foundation.Resonant
