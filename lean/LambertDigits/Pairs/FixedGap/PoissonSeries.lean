import LambertDigits.Arithmetic.Model.PoissonAtom
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Actual Poisson pair masses and their generating series

The pair distribution uses the existing Poisson mass verbatim. It is not
defined through the Fourier integral. The difference is right minus left,
in the integers, and therefore retains negative differences.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the actual product
mass of the two independent Poisson coordinates. -/
def poissonPairMass (μ : ℝ) (nm : ℕ × ℕ) : ℝ :=
  poissonMass μ nm.1 * poissonMass μ nm.2

/-- Paper: app:proof-single-gap (Appendix C.2), the genuine probability
of the integer difference j, before any Fourier representation. -/
def skellamMass (μ : ℝ) (j : ℤ) : ℝ :=
  ∑' nm : ℕ × ℕ, if (nm.2 : ℤ) - nm.1 = j then poissonPairMass μ nm else 0

/-- Paper: app:proof-single-gap (Appendix C.2), nonnegativity of the
actual pair masses. -/
theorem poissonPairMassNonnegative {μ : ℝ} (hμ : 0 ≤ μ) (nm : ℕ × ℕ) :
    0 ≤ poissonPairMass μ nm :=
  mul_nonneg (poisson_mass_nonneg hμ _) (poisson_mass_nonneg hμ _)

/-- Paper: app:proof-single-gap (Appendix C.2), exact normalization
of the actual product distribution. -/
theorem poissonPairMassHasSum {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (poissonPairMass μ) 1 := by
  have h := poisson_mass_has_sum μ
  convert! h.mul h
    (h.summable.mul_of_nonneg h.summable
      (poisson_mass_nonneg hμ) (poisson_mass_nonneg hμ)) using 1 <;>
    simp only [poissonPairMass, one_mul]

/-- Paper: app:proof-single-gap (Appendix C.2), the actual point-mass
sum is convergent. -/
theorem skellamMassSummable {μ : ℝ} (hμ : 0 ≤ μ) (j : ℤ) :
    Summable (fun nm : ℕ × ℕ =>
      if (nm.2 : ℤ) - nm.1 = j then poissonPairMass μ nm else 0) := by
  apply Summable.of_nonneg_of_le _ _ (poissonPairMassHasSum hμ).summable
  · intro nm
    split_ifs
    · exact poissonPairMassNonnegative hμ nm
    · exact le_rfl
  · intro nm
    split_ifs
    · exact le_rfl
    · exact poissonPairMassNonnegative hμ nm

/-- Paper: app:proof-single-gap (Appendix C.2), nonnegativity of the
actual difference probabilities. -/
theorem skellamMassNonnegative {μ : ℝ} (hμ : 0 ≤ μ) (j : ℤ) :
    0 ≤ skellamMass μ j := by
  apply tsum_nonneg
  intro nm
  split_ifs
  · exact poissonPairMassNonnegative hμ nm
  · exact le_rfl

/-- Paper: app:proof-single-gap (Appendix C.2), the actual integer
difference masses sum exactly to one. -/
theorem skellamMassHasSum {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (skellamMass μ) 1 := by
  have h := (poissonPairMassHasSum hμ).tsum_fiberwise
    (fun nm : ℕ × ℕ => (nm.2 : ℤ) - nm.1)
  apply h.congr_fun
  intro j
  simp only [skellamMass, tsum_subtype, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff]

/-- Paper: app:proof-single-gap (Appendix C.2), the actual central
mass is strictly positive, including the zero Poisson parameter. -/
theorem skellamMassZeroPositive {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < skellamMass μ 0 := by
  have hh := (skellamMassSummable hμ 0).le_tsum (0, 0) (by
    intro nm _
    split_ifs
    · exact poissonPairMassNonnegative hμ nm
    · exact le_rfl)
  have hp : 0 < poissonPairMass μ (0, 0) := by
    simp only [poissonPairMass, poissonMass, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    positivity
  have hbound : poissonPairMass μ (0, 0) ≤ skellamMass μ 0 := by
    convert! hh using 1 <;> norm_num [skellamMass]
  exact hp.trans_le hbound

/-- Paper: app:proof-single-gap (Appendix C.2), the entire generating
series of the actual Poisson mass, used to identify its characteristic function. -/
theorem poissonGeneratingSeries (μ : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => (poissonMass μ n : ℂ) * z ^ n)
      (Complex.exp ((μ : ℂ) * (z - 1))) := by
  have he : HasSum (fun n : ℕ => ((μ : ℂ) * z) ^ n / (n.factorial : ℂ))
      (Complex.exp ((μ : ℂ) * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ((μ : ℂ) * z)
  have hh := he.mul_left (Complex.exp (-(μ : ℂ)))
  rw [← Complex.exp_add] at hh
  convert hh using 1
  · funext n
    simp only [poissonMass, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_pow]
    ring
  · congr 1
    ring

end LambertDigits.Pairs.FixedGap
