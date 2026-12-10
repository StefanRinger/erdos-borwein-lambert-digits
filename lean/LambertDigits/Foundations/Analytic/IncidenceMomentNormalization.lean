import LambertDigits.Additive.Model.TameParameters
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Exact normalization of arithmetic moments by the original incidence
count I=M L', rather than by the core cell count J=M(ell-x0). -/
noncomputable section
open Filter LambertDigits.Additive.Model.TameParameters LambertDigits.Arithmetic.Model.PaperParameter
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:arith-target-squares (Equation B.41), the original incidence count is eventually positive. -/
theorem incidenceCountEventuallyPositive (C : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ Y : ℝ in atTop, 0 < (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) := by
  filter_upwards [eventually_x0_lt_ell C] with Y hx
  have hL : 0 < LambertDigits.Additive.Model.TameParameters.LPrime C Y := by
    dsimp only [LambertDigits.Additive.Model.TameParameters.LPrime]; omega
  exact Nat.cast_pos.mpr (Nat.mul_pos (LambertDigits.Arithmetic.Model.PaperArray.M_pos Y hη hη1) hL)

/-- Paper: eq:arith-target-squares (Equation B.41), the exact core-to-incidence normalization tends to one. -/
theorem coreCellsDivIncidencesTendstoOne (C : ℕ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y : ℝ => (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.I C Y η) atTop (𝓝 1) := by
  simpa only [inv_div, inv_one] using (I_div_J_tendsto C hη hη1).inv₀ one_ne_zero

/-- Paper: eq:arith-target-squares (Equation B.41), changing from the actual core cells
 to the original incidence count preserves a proved moment limit. -/
theorem momentDivideByIncidences (C : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {l : Filter ℝ} (hl : l ≤ atTop) (f : ℝ → ℝ) (b : ℝ)
    (hf : Tendsto (fun Y => f Y / LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 b)) :
    Tendsto (fun Y => f Y / LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 b) := by
  have hh := hf.mul ((coreCellsDivIncidencesTendstoOne C hη hη1).mono_left hl)
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [(eventually_x0_lt_ell C).filter_mono hl] with Y hx
  have hJ : (LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) ≠ 0 := by
    exact_mod_cast (J_pos C Y hη hη1 hx).ne'
  field_simp [hJ]

/-- Paper: eq:arith-weighted-first (Equation B.44), a zero normalized error is the literal little-o(I) error. -/
theorem littleOIncidencesOfRatioZero (C : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {l : Filter ℝ} (hl : l ≤ atTop) (f : ℝ → ℝ)
    (hf : Tendsto (fun Y => f Y / LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 0)) :
    f =o[l] (fun Y => (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr hf
  filter_upwards [(incidenceCountEventuallyPositive C hη hη1).filter_mono hl] with Y hI
  intro hzero
  exact (hI.ne' hzero).elim

end LambertDigits.Foundations.Analytic
