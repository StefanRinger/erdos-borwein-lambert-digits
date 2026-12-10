import LambertDigits.Rates.Pisot.NormalizedSelectionRate
import LambertDigits.Rates.Pisot.DigitFiberBudget

/-! Actual full greedy entropy on the quantitative nearby reading scale. -/
noncomputable section
open Filter Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence MeasureTheory
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}
set_option backward.isDefEq.respectTransparency false

/-- The actual normalized greedy expansion satisfies the quantitative entropy lower bound.
The original coefficient series has no sign or magnitude restriction. -/
theorem normalized_near_scale_digit_entropy_rate (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) (J : ℕ) (hJ : 0<J)
    (hgrid : admissibleGrid (companionMatrix (minpoly ℤ β)) J) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀ theta : ℝ,0<theta→theta≤1/6→2/theta≤(Y:ℝ)→
      ∃ V : ℝ,(Y:ℝ)≤V ∧ V≤(1+theta)*(Y:ℝ) ∧
        (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*logb 2 β-
          (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*(C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)/theta)≤
        empiricalNamesEntropy (greedyDigit β (normalizedValue β (betaSeries β d.coeff)))
          (LambertDigits.Rates.Arithmetic.ell d Y) V := by
  obtain ⟨C,hC,hmain⟩:=normalized_near_scale_cube_entropy_rate d hβ hq J hJ hgrid
  obtain ⟨D⟩:=(companion_isPisotMatrix hβ).exists_spectralData
  let Cf:=4*digitFiberRateConstant hβ (digitGridSize hβ D J)
  have hCf : 0≤Cf:=by dsimp [Cf]; positivity [digitFiberRateConstant_nonneg hβ (digitGridSize hβ D J)]
  refine ⟨3*C+Cf,by positivity,?_⟩
  filter_upwards [hmain,digitFiber_budget_eventually d hβ (digitGridSize hβ D J),
    (LambertDigits.Rates.Arithmetic.nu_tendsto d).eventually_ge_atTop 1,
    d.wordLengthNat_tendsto.eventually_ge_atTop 1] with Y hm hcost hnu hell
  intro theta ht htm hY
  obtain ⟨V,hV,hV',hH⟩:=hm theta ht htm hY
  refine ⟨V,hV,hV',?_⟩
  have he : (0:ℝ)<LambertDigits.Rates.Arithmetic.ell d Y:=by exact_mod_cast hell
  have hy2 :=LambertDigits.Rates.rate_scale_two_le ht (by linarith) hY
  have hcomp:=averagedCubeBlockEntropy_le_greedy_entropy hβ D
    (normalizedValue_mem_Ico hβ.1 (betaSeries β d.coeff)) hell J hJ
    (show 1≤V by linarith)
  have hc := (div_le_iff₀ he).mp hcost
  change _≤Cf*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)*(LambertDigits.Rates.Arithmetic.ell d Y:ℝ) at hc
  have hw:=budgetWeight_nonneg hnu
  have hsmall : Cf*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)*(LambertDigits.Rates.Arithmetic.ell d Y:ℝ)≤
      (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*(Cf*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)/theta) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ ht).mpr
    have hz : 0≤Cf*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)*(LambertDigits.Rates.Arithmetic.ell d Y:ℝ):=by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show theta≤1 by linarith) hz]
  have heq : (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*((3*C+Cf)*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)/theta)=
      3*LambertDigits.Rates.Arithmetic.ell d Y*(C*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y))/theta+
      (LambertDigits.Rates.Arithmetic.ell d Y:ℝ)*(Cf*budgetWeight (LambertDigits.Rates.Arithmetic.nu d Y)/theta):=by ring
  rw [heq]
  dsimp only [pisotDegree] at hH hcomp ⊢
  nlinarith [hcomp]

end LambertDigits.Rates.Pisot
