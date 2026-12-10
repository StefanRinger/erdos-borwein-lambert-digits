import LambertDigits.Applications.Extensions.D4PureFourierRates
import LambertDigits.Applications.Extensions.Assumptions
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The literal full logarithmic Fourier formula.

The original pure Fourier series has a proved summable circle-norm
budget already. Consequently the pointwise logarithmic formula itself
does not need the stronger first real mark moment. A contract-taking
adapter is supplied for the quantitative-tail assembly, where that
moment is consumed separately. No complex logarithm is used.
-/

noncomputable section
open MeasureTheory LambertDigits.Binary LambertDigits.Digits.Laws
open scoped Classical BigOperators Topology NNReal
namespace LambertDigits.Applications.Extensions
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the genuine
complete Fourier coefficient is the exponential of its summable pure
Poisson exponent, at every actual integer frequency. -/
theorem d4FourierExponential (ψ : ℕ) (k : ℤ) :
    d4Fourier ψ k = Complex.exp (∑' i : PureIndex 1, d4PureFourierTerm ψ k i) := by
  rw [d4Fourier, d4CircleEqPoisson]
  exact poissonCircleLaw_fourier (pureRate d4PureData ψ) (pureJump 2 1)
    (d4PureCircleBudget ψ) k

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the literal
original natural-mark cosine summand, with the original source parity. -/
def d4CosineTerm (ψ : ℕ) (k : ℤ) (j u : ℕ) : ℝ :=
  d4MarkDensity u ((ψ + j + 1) % 2) *
    (Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the full real
double Fourier-exponent family is summable before it is reordered.
This follows from the actual pure circle budget, independently of the
stronger first real mark moment used for the quantitative tail. -/
theorem d4CosineTermSummable (ψ : ℕ) (k : ℤ) :
    Summable (Function.uncurry (d4CosineTerm ψ k)) := by
  have hr : Summable (fun i : PureIndex 1 => (d4PureFourierTerm ψ k i).re) :=
    (Complex.hasSum_re (d4PureFourierTermSummable ψ k).hasSum).summable
  have hn : Summable (fun ju : ℕ × ℕ =>
      (d4PureFourierTerm ψ k (d4NaturalPureIndex ju)).re) := by
    simpa only [Function.comp_def] using hr.comp_injective d4NaturalPureIndexInjective
  have htwo : Summable (fun ju : ℕ × ℕ => 2 * d4CosineTerm ψ k ju.1 ju.2) := by
    apply hn.congr
    intro ju
    rcases ju with ⟨j, u⟩
    simpa only [d4CosineTerm] using d4PureFourierTermRealNatural ψ j u k
  exact (summable_mul_left_iff (by norm_num : (2 : ℝ) ≠ 0)).mp htwo

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the literal
logarithmic norm formula for the complete original circle law. Real
parts commute with a genuinely summable exponent, the natural insertion
is injective and contains its support, and both infinite sums are actual
convergent sums. -/
theorem d4FourierLogFormulaOfPure (ψ : ℕ) (k : ℤ) :
    Real.log ‖d4Fourier ψ k‖ =
      2 * ∑' j : ℕ, ∑' u : ℕ,
        d4MarkDensity u ((ψ + j + 1) % 2) *
          (Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1) := by
  have hc := d4PureFourierTermSummable ψ k
  have hr : Summable (fun i : PureIndex 1 => (d4PureFourierTerm ψ k i).re) :=
    (Complex.hasSum_re hc.hasSum).summable
  have hn : Summable (fun ju : ℕ × ℕ =>
      (d4PureFourierTerm ψ k (d4NaturalPureIndex ju)).re) := by
    simpa only [Function.comp_def] using hr.comp_injective d4NaturalPureIndexInjective
  have hreindex := d4NaturalPureIndexInjective.tsum_eq
    (f := fun i : PureIndex 1 => (d4PureFourierTerm ψ k i).re)
    (d4PureFourierRealSupport ψ k)
  rw [d4FourierExponential, Complex.norm_exp, Real.log_exp, Complex.re_tsum hc,
    ← hreindex, hn.tsum_prod]
  simp_rw [d4PureFourierTermRealNatural, tsum_mul_left]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the pointwise
logarithmic formula in the interface used by the full first-moment tail
argument. The named moment contract is explicit here; the stronger
pointwise theorem above proves that it is needed only for that later
quantitative tail, not for the legitimacy of this logarithm. -/
theorem d4FourierLogFormula (_hMoment : D4FullMarkMomentBound d4MarkDensity)
    (ψ : ℕ) (k : ℤ) :
    Real.log ‖d4Fourier ψ k‖ =
      2 * ∑' j : ℕ, ∑' u : ℕ,
        d4MarkDensity u ((ψ + j + 1) % 2) *
          (Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1) :=
  d4FourierLogFormulaOfPure ψ k

end LambertDigits.Applications.Extensions
