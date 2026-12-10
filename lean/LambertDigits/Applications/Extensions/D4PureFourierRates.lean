import LambertDigits.Applications.Extensions.D4Circle
import Mathlib.Analysis.Complex.Trigonometric

/-! Original pure rates, jumps, and an exact natural-index
embedding. Summability is inherited from the already proved circle-norm
budget; the separate full first moment is needed for quantitative tails. -/

noncomputable section
open MeasureTheory LambertDigits.Binary LambertDigits.Digits.Laws
open scoped Classical BigOperators Topology NNReal
namespace LambertDigits.Applications.Extensions
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the positive-column
pure rates have their genuine summable circle-norm budget. -/
theorem d4PureCircleBudget (ψ : ℕ) :
    Summable (fun i : PureIndex 1 =>
      (pureRate d4PureData ψ i : ℝ) * ‖(pureJump 2 1 i : UnitAddCircle)‖) := by
  let E : Set (PureAllIndex 1) := {i | 0 < i.1}
  let e := purePositiveIndexEquiv 1
  have hm := pureAll_circle_budget_summable (r := 1) d4PureData
    (by norm_num) (by norm_num) (by norm_num) ψ
  have hmE := hm.subtype (· ∈ E)
  have hmR : Summable (fun i : PureIndex 1 =>
      (pureAllRate d4PureData ψ (e i).1 : ℝ) * ‖(pureJump 2 1 i : UnitAddCircle)‖) := by
    simpa only [Function.comp_def, e, pureAllJump_positive_eq] using
      hmE.comp_injective e.injective
  apply hmR.congr
  intro i
  rcases pureAllRate_positive_compatible d4PureData (by norm_num)
    (by norm_num [phasePeriod] : 0 < phasePeriod 1 2) ψ i with hrate | hjump
  · rw [hrate]
  · simp [hjump]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the natural
column/mark pair is inserted into the literal pure index, with its unique
Fin 1 residue and the unchanged signed integer mark. -/
def d4NaturalPureIndex (ju : ℕ × ℕ) : PureIndex 1 := (ju.1, 0, (ju.2 : ℤ))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact
natural-mark insertion does not identify distinct columns or marks. -/
theorem d4NaturalPureIndexInjective : Function.Injective d4NaturalPureIndex := by
  intro a b hab
  apply Prod.ext
  · simpa only [d4NaturalPureIndex] using
      congrArg (fun i : PureIndex 1 => i.1) hab
  · have hu : (a.2 : ℤ) = (b.2 : ℤ) := congrArg (fun i : PureIndex 1 => i.2.2) hab
    exact_mod_cast hu

/-- Paper: prop:carry-phase-d4 (Proposition D.2), all nonnegative
signed pure indices lie in the actual natural-mark insertion. -/
theorem d4NaturalPureIndexRange (i : PureIndex 1) (hi : 0 ≤ i.2.2) :
    i ∈ Set.range d4NaturalPureIndex := by
  rcases i with ⟨j, a, u⟩
  have ha : a = 0 := Subsingleton.elim _ _
  refine ⟨(j, u.toNat), ?_⟩
  simp only [d4NaturalPureIndex, ha, Int.toNat_of_nonneg hi]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
nonpositive signed pure mark has zero Poisson rate. -/
theorem d4PureRateNonpositive (ψ : ℕ) (i : PureIndex 1) (hi : i.2.2 ≤ 0) :
    pureRate d4PureData ψ i = 0 := by
  unfold pureRate
  split_ifs
  · rw [d4PureMarkDensityNonpositive i.2.2 _ hi]
    simp
  · rfl

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the natural-index
pure rate is exactly twice the original source-phase mark density. The
zero masses already handle zero and even natural marks. -/
theorem d4PureRateNatural (ψ j u : ℕ) :
    (pureRate d4PureData ψ (d4NaturalPureIndex (j, u)) : ℝ) =
      2 * d4MarkDensity u ((ψ + j + 1) % 2) := by
  have hphase : ((-((ψ : ℤ) + (j : ℤ) + 1)) % 2).toNat =
      (ψ + j + 1) % 2 := by omega
  have hdensity : pureMarkDensity d4PureData 1 (u : ℤ)
      (-((ψ : ℤ) + (j : ℤ) + 1)) = d4MarkDensity u ((ψ + j + 1) % 2) := by
    rw [d4PureMarkDensityModulo, hphase]
  by_cases hcop : Nat.Coprime u 2
  · have hu : (u : ℤ) ≠ 0 := by
      intro hz
      have hu0 : u = 0 := by exact_mod_cast hz
      subst u
      norm_num at hcop
    have hnonneg : 0 ≤ 2 * d4MarkDensity u ((ψ + j + 1) % 2) :=
      mul_nonneg (by norm_num) (d4MarkDensityNonnegative _ _)
    simp only [pureRate, d4NaturalPureIndex, Fin.val_zero, Int.natAbs_natCast]
    rw [if_pos ⟨hu, hcop⟩]
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, div_one,
      one_mul, zero_sub]
    rw [hdensity, Real.coe_toNNReal _ hnonneg]
  · have hz := d4MarkDensityZeroOfNotCoprime u ((ψ + j + 1) % 2) hcop
    simp [pureRate, d4NaturalPureIndex, Int.natAbs_natCast, hcop, hz]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual pure
jump is the original odd mark divided by its binary column power. -/
theorem d4PureJumpNatural (j u : ℕ) :
    pureJump 2 1 (d4NaturalPureIndex (j, u)) =
      (u : ℝ) / (2 : ℝ) ^ (j + 1) := by
  simp [pureJump, d4NaturalPureIndex]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the real part
of the existing Fourier character is its literal cosine. -/
theorem d4PhaseCharacterReal (x : ℝ) :
    (phaseChar x).re = Real.cos (2 * Real.pi * x) := by
  simp [phaseChar, Complex.exp_re]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual
absolutely convergent pure Fourier exponent term. -/
def d4PureFourierTerm (ψ : ℕ) (k : ℤ) (i : PureIndex 1) : ℂ :=
  (pureRate d4PureData ψ i : ℂ) * (phaseChar ((k : ℝ) * pureJump 2 1 i) - 1)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the genuine
pure Fourier exponent is summable before any order of summation changes. -/
theorem d4PureFourierTermSummable (ψ : ℕ) (k : ℤ) :
    Summable (d4PureFourierTerm ψ k) :=
  poissonCircleFourierTerm_summable (pureRate d4PureData ψ) (pureJump 2 1)
    (d4PureCircleBudget ψ) k

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the natural
part of the genuine pure exponent is exactly the original cosine term. -/
theorem d4PureFourierTermRealNatural (ψ j u : ℕ) (k : ℤ) :
    (d4PureFourierTerm ψ k (d4NaturalPureIndex (j, u))).re =
      2 * (d4MarkDensity u ((ψ + j + 1) % 2) *
        (Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1)) - 1)) := by
  change (((pureRate d4PureData ψ (d4NaturalPureIndex (j, u)) : ℝ) : ℂ) *
    (phaseChar ((k : ℝ) * pureJump 2 1 (d4NaturalPureIndex (j, u))) - 1)).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
  rw [d4PureRateNatural, d4PureJumpNatural, d4PhaseCharacterReal]
  have harg : 2 * Real.pi * ((k : ℝ) * ((u : ℝ) / (2 : ℝ) ^ (j + 1))) =
      2 * Real.pi * (k : ℝ) * (u : ℝ) / (2 : ℝ) ^ (j + 1) := by ring
  rw [harg]
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every nonzero
real Fourier term is indexed by a genuine nonnegative natural mark. -/
theorem d4PureFourierRealSupport (ψ : ℕ) (k : ℤ) :
    Function.support (fun i => (d4PureFourierTerm ψ k i).re) ⊆
      Set.range d4NaturalPureIndex := by
  intro i hi
  apply d4NaturalPureIndexRange
  by_contra hneg
  have hz := d4PureRateNonpositive ψ i (le_of_lt (lt_of_not_ge hneg))
  exact hi (by simp [d4PureFourierTerm, hz])

end LambertDigits.Applications.Extensions
