import LambertDigits.Additive.ActiveParameters
import Mathlib.Data.Nat.GCD.BigOperators

/-! # The saturated modulus at the exact active scale

The auxiliary index exp(exp ξ) reuses only the scalar algebraic parameter
functions of LambertDigits.Arithmetic.Model. The true sample size remains dilation(ξ) times Y.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an algebraic parameter index, not a source sample. -/
def parameterIndex (w : ℕ → ℕ) (Y : ℝ) : ℝ :=
  Real.exp (Real.exp (activeScale w Y))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact scalar reparametrization. -/
@[simp] theorem parameterIndexLambda (w : ℕ → ℕ) (Y : ℝ) :
    LambertDigits.Arithmetic.Model.PaperParameter.lambda (parameterIndex w Y) = activeScale w Y := by
  simp only [parameterIndex,LambertDigits.Arithmetic.Model.PaperParameter.lambda,Real.log_exp]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact logarithmic reparametrization. -/
@[simp] theorem parameterIndexNu (w : ℕ → ℕ) (Y : ℝ) :
    LambertDigits.Arithmetic.Model.PaperParameter.nu (parameterIndex w Y) = logScale w Y := by
  simp only [LambertDigits.Arithmetic.Model.PaperParameter.nu,parameterIndexLambda,logScale]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact integer dilation adapter. -/
theorem dilationEqPaper (w : ℕ → ℕ) (Y : ℝ) :
    dilation w Y = LambertDigits.Arithmetic.Model.PaperParameter.D (parameterIndex w Y) := by
  simp only [dilation,LambertDigits.Arithmetic.Model.PaperParameter.D,parameterIndexNu]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact small-prime cutoff adapter. -/
theorem primeCutoffEqPaper (w : ℕ → ℕ) (Y : ℝ) :
    primeCutoff w Y = LambertDigits.Arithmetic.Model.PaperParameter.P (parameterIndex w Y) := by
  simp only [primeCutoff,LambertDigits.Arithmetic.Model.PaperParameter.P,parameterIndexLambda]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact saturation exponent adapter. -/
theorem modulusExponentEqPaper (w : ℕ → ℕ) (Y : ℝ) (p : ℕ) :
    modulusExponent w Y p = LambertDigits.Arithmetic.Model.PaperParameter.exponentQ (parameterIndex w Y) p := by
  simp only [modulusExponent,LambertDigits.Arithmetic.Model.PaperParameter.exponentQ,parameterIndexNu]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact saturated modulus adapter. -/
theorem modulusEqPaper (w : ℕ → ℕ) (Y : ℝ) :
    modulus w Y = LambertDigits.Arithmetic.Model.PaperParameter.Q (parameterIndex w Y) := by
  simp only [modulus,LambertDigits.Arithmetic.Model.PaperParameter.Q,primeCutoffEqPaper,modulusExponentEqPaper]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), positive actual modulus. -/
theorem modulusPos (w : ℕ → ℕ) (Y : ℝ) : 0 < modulus w Y := by
  rw [modulusEqPaper]
  exact LambertDigits.Arithmetic.Model.PaperParameter.Q_pos _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every positive integer up to D squared divides the actual modulus. -/
theorem smallIntegerDvdModulus {w : ℕ → ℕ} {Y : ℝ}
    (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y)
    {n : ℕ} (hn : 0 < n) (hnD : n ≤ dilation w Y ^ 2) :
    n ∣ modulus w Y := by
  rw [modulusEqPaper]
  apply LambertDigits.Arithmetic.Model.PaperParameter.dvd_Q_of_le_D_sq
  · simpa only [parameterIndexLambda] using hξ
  · simpa only [parameterIndexNu] using hν
  · exact hn
  · simpa only [dilationEqPaper] using hnD

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every fixed positive period divides Q/d uniformly in the retained dilations. -/
theorem fixedPeriodDvdQuotient {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (q : ℕ) (hq : 0 < q) :
    ∀ᶠ Y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ dilation w Y →
      q ∣ modulus w Y / d := by
  filter_upwards [(activeScaleTendsto hdiv).eventually_ge_atTop 1,
    (logScaleTendsto hdiv).eventually_ge_atTop 1,
    (dilationTendsto hdiv).eventually_ge_atTop q] with Y hξ hν hqD d hd hdD
  have hdQ : d ∣ modulus w Y :=
    smallIntegerDvdModulus hξ hν hd (by nlinarith)
  apply (Nat.dvd_div_iff_mul_dvd hdQ).mpr
  exact smallIntegerDvdModulus hξ hν (Nat.mul_pos hd hq) (by nlinarith)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the inherited explicit modulus size bound. -/
theorem modulusLogBound {w : ℕ → ℕ} {Y : ℝ}
    (hξ : 1 ≤ activeScale w Y) (hν : 1 ≤ logScale w Y) :
    Real.log (modulus w Y : ℝ) ≤ 86 * activeScale w Y ^ 13 := by
  rw [modulusEqPaper]
  simpa only [parameterIndexLambda] using
    LambertDigits.Arithmetic.Model.PaperParameter.log_Q_le (Y := parameterIndex w Y)
      (by simpa only [parameterIndexLambda] using hξ)
      (by simpa only [parameterIndexNu] using hν)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), primes strictly above P are coprime to the literal saturated modulus. -/
theorem primeCoprimeModulus {w : ℕ → ℕ} {Y : ℝ} {p : ℕ}
    (hp : p.Prime) (hP : primeCutoff w Y < p) : p.Coprime (modulus w Y) := by
  unfold modulus
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply Nat.Coprime.pow_right
  apply (Nat.coprime_primes hp (Nat.prime_of_mem_primesLE hq)).mpr
  intro hpq
  have hqP := Nat.le_of_mem_primesLE hq
  omega

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.smallIntegerDvdModulus
#print axioms LambertDigits.Additive.Active.fixedPeriodDvdQuotient
#print axioms LambertDigits.Additive.Active.modulusLogBound
#print axioms LambertDigits.Additive.Active.primeCoprimeModulus
