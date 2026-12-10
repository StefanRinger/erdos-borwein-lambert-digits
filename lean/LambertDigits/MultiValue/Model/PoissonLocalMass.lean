import LambertDigits.MultiValue.Model.NormalityLocalMass
import LambertDigits.Resonance.Geometry.Converse.PoissonMasses

/-! # Poisson lower masses in an arbitrary fixed central band

The multivalue argument needs a central band with any fixed
radius, because the other active classes contribute a bounded typical
shift. The one-value band has a fixed numerical radius. We use its
proved mode estimate and exact local comparison to obtain the required
uniform statement, then sum over genuinely half-open windows.
-/

noncomputable section
open Filter Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology BigOperators

namespace LambertDigits.MultiValue.Model

/-- an explicit positive constant for a fixed
central-band radius. It depends only on the radius, not on the mean.
-/
def fixedRadiusPoissonConstant (T : ℝ) : ℝ :=
  Real.exp (-((T + 2) ^ 2)) / 6

theorem fixedRadiusPoissonConstant_pos (T : ℝ) :
    0 < fixedRadiusPoissonConstant T := by
  unfold fixedRadiusPoissonConstant
  positivity

/-- the original exact local comparison gives a lower
mass throughout any fixed T-sigma band.
-/
theorem poisson_fixed_radius_lower_of_mode {μ T : ℝ}
    (hT : 0 ≤ T) (hμ : 4 * (T + 1) ^ 2 ≤ μ)
    (hmode : (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * μ) ≤
      poissonWeight μ ⌊μ⌋₊) {k : ℕ}
    (hk : |(k : ℝ) - μ| ≤ T * Real.sqrt μ) :
    fixedRadiusPoissonConstant T / Real.sqrt μ ≤ poissonWeight μ k := by
  have hμ4 : 4 ≤ μ := by nlinarith
  have hμpos : 0 < μ := by linarith
  have hspos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμpos
  have hsnonneg := hspos.le
  have hsquare := Real.sq_sqrt hμpos.le
  have hslarge : 2 * (T + 1) ≤ Real.sqrt μ := by nlinarith
  have hsone : 1 ≤ Real.sqrt μ := by linarith
  have hfloorlo : (⌊μ⌋₊ : ℝ) ≤ μ := Nat.floor_le hμpos.le
  have hfloorhi : μ < (⌊μ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hlowerk : μ / 2 ≤ (k : ℝ) := by
    have hproduct := mul_nonneg (sub_nonneg.mpr hslarge) hsnonneg
    have hleft := (abs_le.mp hk).1
    nlinarith
  have hlowerfloor : μ / 2 ≤ (⌊μ⌋₊ : ℝ) := by linarith
  have hdist : |(k : ℝ) - (⌊μ⌋₊ : ℝ)| ≤ (T + 1) * Real.sqrt μ := by
    rw [abs_le]
    obtain ⟨hklo, hkhi⟩ := abs_le.mp hk
    constructor <;> nlinarith
  have hlocal := poisson_local_lower_of_distance hμpos (half_pos hμpos) k ⌊μ⌋₊
    hfloorlo hfloorhi.le hlowerk hlowerfloor
    (by positivity : 0 ≤ (T + 1) * Real.sqrt μ) hdist
  have hquadratic :
      ((T + 1) * Real.sqrt μ) * ((T + 1) * Real.sqrt μ + 1) /
        (2 * (μ / 2)) ≤ (T + 2) ^ 2 := by
    rw [show 2 * (μ / 2) = μ by ring]
    apply (div_le_iff₀ hμpos).mpr
    have hsle : Real.sqrt μ ≤ μ := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hsle (show 0 ≤ T + 1 by linarith)
    nlinarith [sq_nonneg T]
  have hexp : Real.exp (-((T + 2) ^ 2)) ≤
      Real.exp (-(((T + 1) * Real.sqrt μ) *
        ((T + 1) * Real.sqrt μ + 1) / (2 * (μ / 2)))) :=
    Real.exp_le_exp.mpr (neg_le_neg hquadratic)
  have hmode6 := (poisson_mode_half_ge_sixth hμpos).trans hmode
  calc
    fixedRadiusPoissonConstant T / Real.sqrt μ =
        Real.exp (-((T + 2) ^ 2)) * (1 / (6 * Real.sqrt μ)) := by
      unfold fixedRadiusPoissonConstant
      ring
    _ ≤ Real.exp (-((T + 2) ^ 2)) * poissonWeight μ ⌊μ⌋₊ :=
      mul_le_mul_of_nonneg_left hmode6 (Real.exp_pos _).le
    _ ≤ Real.exp (-(((T + 1) * Real.sqrt μ) *
        ((T + 1) * Real.sqrt μ + 1) / (2 * (μ / 2)))) *
          poissonWeight μ ⌊μ⌋₊ :=
      mul_le_mul_of_nonneg_right hexp (poissonWeight_pos hμpos _).le
    _ ≤ poissonWeight μ k := hlocal

/-- uniform central mass for any fixed radius;
the mode bound is a proved eventual estimate, not an extra input.
-/
theorem poisson_fixed_radius_lower_eventually (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ μ : ℝ in atTop, ∀ k : ℕ,
      |(k : ℝ) - μ| ≤ T * Real.sqrt μ →
        fixedRadiusPoissonConstant T / Real.sqrt μ ≤ poissonWeight μ k := by
  have hm := poisson_mode_lower_eventually (ε := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hm, eventually_ge_atTop (4 * (T + 1) ^ 2)] with μ hmode hμ
  intro k hk
  apply poisson_fixed_radius_lower_of_mode hT hμ _ hk
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hmode

/-- A shifted half-open lattice
window inside a fixed central band has mass proportional to its length.
All integer arguments in that band are explicitly required nonnegative.
-/
theorem poisson_halfOpen_window_lower_eventually (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ μ : ℝ in atTop, ∀ x length : ℝ, 1 ≤ length →
      (∀ z ∈ halfOpenIntegerWindow x length, 0 ≤ z ∧
        |(z : ℝ) - μ| ≤ T * Real.sqrt μ) →
      (length / 2) * (fixedRadiusPoissonConstant T / Real.sqrt μ) ≤
        ∑ z ∈ halfOpenIntegerWindow x length,
          LambertDigits.Resonance.Geometry.Converse.integerPoissonWeight μ z := by
  filter_upwards [poisson_fixed_radius_lower_eventually T hT,
    eventually_ge_atTop (1 : ℝ)] with μ hmass hμ
  intro x length hlength hwindow
  apply halfOpenIntegerWindow_mass_lower x length
    (fixedRadiusPoissonConstant T / Real.sqrt μ)
    (LambertDigits.Resonance.Geometry.Converse.integerPoissonWeight μ) hlength
    (div_nonneg (fixedRadiusPoissonConstant_pos T).le (Real.sqrt_nonneg μ))
  intro z hz
  obtain ⟨hznonneg, hzband⟩ := hwindow z hz
  rw [LambertDigits.Resonance.Geometry.Converse.integerPoissonWeight_of_nonneg hznonneg]
  apply hmass
  simpa only [LambertDigits.Resonance.Geometry.Converse.int_toNat_cast_real hznonneg] using hzband

end LambertDigits.MultiValue.Model
