import LambertDigits.PrimeInputs.LargeHeightPrimePowers
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mellin inversion of the exponential weight

The first theorem directly specializes Mathlib Mellin inversion to exp(-x).
Vertical Gamma integrability remains visible as an ordinary analytic
hypothesis until discharged by the separate Gamma component.
-/

noncomputable section
open MeasureTheory Set Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- The Mellin transform of exp(-x) is Gamma(s) on Re(s)>0. -/
theorem mellin_exp_neg_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => (Real.exp (-x) : ℂ)) s = Complex.Gamma s := by
  rw [← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral hs]

/-- Convergence of the Mellin transform comes from the Gamma integral. -/
theorem mellinConvergent_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent (fun x : ℝ => (Real.exp (-x) : ℂ)) (σ : ℂ) := by
  simpa only [MellinConvergent, smul_eq_mul, mul_comm] using
    (Complex.GammaIntegral_convergent (s := (σ : ℂ)) hσ)

/-- Exact Mellin inversion; the normalization is 1/(2π) after
parametrizing the vertical line as s=σ+iv. -/
theorem mellinInv_Gamma_eq_exp_neg {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x)
    (hΓ : Complex.VerticalIntegrable Complex.Gamma σ) :
    mellinInv σ Complex.Gamma x = (Real.exp (-x) : ℂ) := by
  let f : ℝ → ℂ := fun x => (Real.exp (-x) : ℂ)
  have hline (y : ℝ) :
      mellin f ((σ : ℂ) + (y : ℂ) * Complex.I) =
      Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    exact mellin_exp_neg_eq_Gamma (by simpa using hσ)
  have hF : Complex.VerticalIntegrable (mellin f) σ := by
    apply hΓ.congr
    filter_upwards [] with y
    exact (hline y).symm
  have hcont : ContinuousAt f x := by dsimp [f]; fun_prop
  have hinv := mellinInv_mellin_eq σ f hx (mellinConvergent_exp_neg hσ) hF hcont
  calc
    mellinInv σ Complex.Gamma x = mellinInv σ (mellin f) x := by
      unfold mellinInv
      congr 1
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hline]
    _ = (Real.exp (-x) : ℂ) := hinv

/-- A harmonically majorized coefficient vanishes at zero. -/
theorem harmonic_majorized_zero {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) : a 0 = 0 := by
  have h := ha 0
  simpa only [Nat.cast_zero, div_zero, norm_le_zero_iff] using h

/-- A summable majorant for the coefficients on every line σ>0. -/
theorem summable_harmonic_mellin {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {σ Y : ℝ}
    (hσ : 0 < σ) (hY : 0 < Y) :
    Summable (fun n : ℕ => ‖a n‖ * ((n : ℝ) / Y) ^ (-σ)) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-σ - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hmajor := hp.mul_left (Y ^ σ)
  apply hmajor.of_nonneg_of_le (fun n =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hY.le) _))
  intro n
  by_cases hn : n = 0
  · subst n
    simp [harmonic_majorized_zero ha, Real.zero_rpow (by linarith : -σ - 1 ≠ 0)]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    ‖a n‖ * ((n : ℝ) / Y) ^ (-σ) ≤ (1 / (n : ℝ)) * ((n : ℝ) / Y) ^ (-σ) :=
      mul_le_mul_of_nonneg_right (ha n) (Real.rpow_nonneg (by positivity) _)
    _ = Y ^ σ * (n : ℝ) ^ (-σ - 1) := by
      rw [Real.div_rpow hn0.le hY.le, Real.rpow_neg hY.le,
        Real.rpow_sub hn0, Real.rpow_one]
      simp only [div_eq_mul_inv, inv_inv]
      ring

/-- The integrand of one coefficient in Mellin inversion. -/
def gammaMellinSummand (a : ℕ → ℂ) (σ Y : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  a n * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * Complex.I)) *
    Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)

/-- The integrand modulus factors exactly into a summable coefficient
majorant and the vertically integrable Gamma modulus. -/
theorem norm_gammaMellinSummand {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (σ : ℝ) {Y : ℝ} (hY : 0 < Y) (n : ℕ) (v : ℝ) :
    ‖gammaMellinSummand a σ Y n v‖ =
      (‖a n‖ * ((n : ℝ) / Y) ^ (-σ)) *
        ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖ := by
  by_cases hn : n = 0
  · subst n
    simp [gammaMellinSummand, ha0]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [gammaMellinSummand, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn0 hY)]
  congr 3
  simp

/-- Integrability of each summand follows from vertical Gamma
integrability and constant modulus of the power along the line. -/
theorem integrable_gammaMellinSummand {a : ℕ → ℂ} (ha0 : a 0 = 0)
    {σ Y : ℝ} (hY : 0 < Y)
    (hΓ : Complex.VerticalIntegrable Complex.Gamma σ) (n : ℕ) :
    Integrable (gammaMellinSummand a σ Y n) := by
  by_cases hn : n = 0
  · subst n
    have heq : gammaMellinSummand a σ Y 0 = fun _ : ℝ => (0 : ℂ) := by
      funext v
      simp [gammaMellinSummand, ha0]
    rw [heq]
    exact integrable_zero ℝ ℂ volume
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hz : (((n : ℝ) / Y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos hn0 hY).ne'
  have hcont : Continuous (fun v : ℝ =>
      a n * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * Complex.I))) := by
    simp_rw [Complex.cpow_def_of_ne_zero hz]
    fun_prop
  apply hΓ.bdd_mul (c := ‖a n‖ * ((n : ℝ) / Y) ^ (-σ)) hcont.aestronglyMeasurable
  filter_upwards [] with v
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn0 hY)]
  exact le_of_eq (by simp)

/-- Summability of integral norms as needed for Fubini. -/
theorem summable_integral_norm_gammaMellinSummand {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {σ Y : ℝ}
    (hσ : 0 < σ) (hY : 0 < Y) :
    Summable (fun n : ℕ => ∫ v : ℝ, ‖gammaMellinSummand a σ Y n v‖) := by
  have hsum := (summable_harmonic_mellin ha hσ hY).mul_right
    (∫ v : ℝ, ‖Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I)‖)
  apply hsum.congr
  intro n
  simp only [norm_gammaMellinSummand (harmonic_majorized_zero ha) σ hY,
    integral_const_mul]

/-- Interchanging the series is justified by absolute integral summability. -/
theorem tsum_integral_gammaMellinSummand {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {σ Y : ℝ}
    (hσ : 0 < σ) (hY : 0 < Y)
    (hΓ : Complex.VerticalIntegrable Complex.Gamma σ) :
    (∑' n : ℕ, ∫ v : ℝ, gammaMellinSummand a σ Y n v) =
      ∫ v : ℝ, ∑' n : ℕ, gammaMellinSummand a σ Y n v :=
  integral_tsum_of_summable_integral_norm
    (integrable_gammaMellinSummand (harmonic_majorized_zero ha) hY hΓ)
    (summable_integral_norm_gammaMellinSummand ha hσ hY)

/-- Scaling the positive real base in the complex power. -/
theorem cpow_nat_div_neg {Y : ℝ} (hY : 0 < Y) (n : ℕ) (s : ℂ) :
    (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) = (Y : ℂ) ^ s * (n : ℂ) ^ (-s) := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hY.le]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, inv_inv]
  ring

/-- The pointwise summed integrand series is the L-series on the right
line; thus the integrated object is more than a formal Euler series. -/
theorem tsum_gammaMellinSummand_eq_LSeries {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (σ : ℝ) {Y : ℝ} (hY : 0 < Y) (v : ℝ) :
    (∑' n : ℕ, gammaMellinSummand a σ Y n v) =
      (Y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) *
        Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I) *
        LSeries a ((σ : ℂ) + (v : ℂ) * Complex.I) := by
  rw [LSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [gammaMellinSummand, cpow_nat_div_neg hY, LSeries.term_def₀ ha0]
  ring

/-- Exact Mellin inversion for one weighted coefficient. -/
theorem coeff_exp_neg_eq_integral_gammaMellinSummand {a : ℕ → ℂ} (ha0 : a 0 = 0)
    {σ Y : ℝ} (hσ : 0 < σ) (hY : 0 < Y)
    (hΓ : Complex.VerticalIntegrable Complex.Gamma σ) (n : ℕ) :
    a n * (Real.exp (-(n : ℝ) / Y) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ, gammaMellinSummand a σ Y n v) := by
  by_cases hn : n = 0
  · subst n
    simp [gammaMellinSummand, ha0]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hi := mellinInv_Gamma_eq_exp_neg hσ (div_pos hn0 hY) hΓ
  simp only [mellinInv, smul_eq_mul, RCLike.real_smul_eq_coe_mul] at hi
  rw [neg_div, ← hi]
  simp only [gammaMellinSummand, mul_assoc, integral_const_mul]
  ac_rfl

/-- The exact smoothed Dirichlet-series identity from Mellin inversion
and established series interchange. Its only analytic hypothesis is
vertical Gamma integrability on the chosen positive line. -/
theorem expSum_eq_mellin_integral {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 1 / (n : ℝ)) {σ Y : ℝ}
    (hσ : 0 < σ) (hY : 0 < Y)
    (hΓ : Complex.VerticalIntegrable Complex.Gamma σ) :
    (∑' n : ℕ, a n * (Real.exp (-(n : ℝ) / Y) : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ, (Y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) *
          Complex.Gamma ((σ : ℂ) + (v : ℂ) * Complex.I) *
          LSeries a ((σ : ℂ) + (v : ℂ) * Complex.I)) := by
  calc
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ, gammaMellinSummand a σ Y n v) :=
      tsum_congr (coeff_exp_neg_eq_integral_gammaMellinSummand
        (harmonic_majorized_zero ha) hσ hY hΓ)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∑' n : ℕ, ∫ v : ℝ, gammaMellinSummand a σ Y n v) := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ v : ℝ, ∑' n : ℕ, gammaMellinSummand a σ Y n v) := by
      rw [tsum_integral_gammaMellinSummand ha hσ hY hΓ]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with v
      exact tsum_gammaMellinSummand_eq_LSeries (harmonic_majorized_zero ha) σ hY v

#print axioms mellinInv_Gamma_eq_exp_neg
#print axioms tsum_integral_gammaMellinSummand
#print axioms expSum_eq_mellin_integral

end LambertDigits.PrimeInputs
