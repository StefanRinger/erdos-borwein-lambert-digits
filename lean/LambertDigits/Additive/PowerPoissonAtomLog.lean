import LambertDigits.Additive.PowerPoissonAtomRates

/-! # The logarithmic atom bound needed by nonlinear antipinning -/
noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
positive power saving of the nonlinear reference atom. -/
def powerAtomDecayExponent (alpha : ℝ) : ℝ := min (1/2) (alpha-1/2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
fibre-growth and Poisson-atom exponents have the exact complementary sum. -/
theorem powerAtomExponentIdentity (alpha : ℝ) :
    max 0 (1-alpha)-1/2 = -powerAtomDecayExponent alpha := by
  unfold powerAtomDecayExponent
  by_cases ha : 1 ≤ alpha
  · rw [max_eq_left (by linarith),min_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith),min_eq_right (by linarith)]
    ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the
constructed reference envelope has an explicit polynomial decay rate. -/
theorem powerPoissonAtomEnvelopePolynomialBound {alpha lambda : ℝ}
    (ha : 1/2 < alpha) (hlambda : 1 ≤ lambda) :
    powerPoissonAtomEnvelope alpha lambda ≤
      (6+4*(5 : ℝ)^(max 0 (1-alpha))/alpha)*lambda^(-powerAtomDecayExponent alpha) := by
  have hlpos : 0 < lambda := by linarith
  have ha0 : 0 < alpha := by linarith
  have hgamma : powerAtomDecayExponent alpha ≤ 1/2 := min_le_left _ _
  have hfirst : 1/sqrt lambda ≤ lambda^(-powerAtomDecayExponent alpha) := by
    calc
      _ = lambda^(-(1/2 : ℝ)) := by rw [Real.sqrt_eq_rpow,Real.rpow_neg hlpos.le,one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlambda (by linarith)
  have hsecond : 1/lambda ≤ lambda^(-powerAtomDecayExponent alpha) := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hlambda (by linarith)
  have hterm : (5*lambda)^(max 0 (1-alpha))/sqrt lambda =
      (5 : ℝ)^(max 0 (1-alpha))*lambda^(-powerAtomDecayExponent alpha) := by
    rw [Real.mul_rpow (by norm_num) hlpos.le,Real.sqrt_eq_rpow]
    calc
      _ = (5 : ℝ)^(max 0 (1-alpha))*(lambda^(max 0 (1-alpha))/lambda^(1/2 : ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_sub hlpos,powerAtomExponentIdentity]
  calc
    _ = 4*(1/sqrt lambda)+(4/alpha)*((5*lambda)^(max 0 (1-alpha))/sqrt lambda)+
        2*(1/lambda) := by unfold powerPoissonAtomEnvelope powerFiberEnvelope; ring
    _ ≤ 4*lambda^(-powerAtomDecayExponent alpha)+
        (4/alpha)*((5*lambda)^(max 0 (1-alpha))/sqrt lambda)+
        2*lambda^(-powerAtomDecayExponent alpha) := by
      gcongr
    _ = _ := by rw [hterm]; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), positivity
of the actual envelope makes the logarithmic antipinning denominator legitimate. -/
theorem powerPoissonAtomEnvelopePositive {alpha lambda : ℝ}
    (ha : 0 < alpha) (hlambda : 0 < lambda) :
    0 < powerPoissonAtomEnvelope alpha lambda := by
  unfold powerPoissonAtomEnvelope powerFiberEnvelope
  positivity

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
reference-atom envelope has the quantitative logarithmic denominator
required by the finite antipinning kernel. -/
theorem powerPoissonAtomLogLowerEventually {alpha : ℝ} (ha : 1/2 < alpha) :
    ∀ᶠ lambda : ℝ in atTop,
      (powerAtomDecayExponent alpha/2)*Real.log lambda ≤
        Real.log (1/powerPoissonAtomEnvelope alpha lambda) := by
  let gamma := powerAtomDecayExponent alpha
  let C : ℝ := 6+4*(5 : ℝ)^(max 0 (1-alpha))/alpha
  have hgamma : 0 < gamma := lt_min (by norm_num) (by linarith)
  filter_upwards [(tendsto_rpow_atTop (show 0 < gamma/2 by positivity)).eventually_ge_atTop C,
    eventually_ge_atTop (1 : ℝ)] with lambda hC hlambda
  have hlpos : 0 < lambda := by linarith
  have hpoly := powerPoissonAtomEnvelopePolynomialBound ha hlambda
  change powerPoissonAtomEnvelope alpha lambda ≤ C*lambda^(-gamma) at hpoly
  have henv : powerPoissonAtomEnvelope alpha lambda ≤ lambda^(-(gamma/2)) := by
    calc
      _ ≤ C*lambda^(-gamma) := hpoly
      _ ≤ lambda^(gamma/2)*lambda^(-gamma) :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hlpos.le _)
      _ = _ := by rw [←Real.rpow_add hlpos]; congr 1; ring
  have hpos := powerPoissonAtomEnvelopePositive (by linarith : 0 < alpha) hlpos
  have hprod := mul_le_mul_of_nonneg_left henv (Real.rpow_nonneg hlpos.le (gamma/2))
  have hone : lambda^(gamma/2)*lambda^(-(gamma/2))=1 := by
    rw [←Real.rpow_add hlpos,add_neg_cancel,Real.rpow_zero]
  rw [hone] at hprod
  have hinv : lambda^(gamma/2) ≤ 1/powerPoissonAtomEnvelope alpha lambda :=
    (le_div_iff₀ hpos).mpr hprod
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hlpos _) hinv
  rw [Real.log_rpow hlpos] at hlog
  exact hlog

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerPoissonAtomEnvelopePolynomialBound
#print axioms LambertDigits.Additive.powerPoissonAtomLogLowerEventually
