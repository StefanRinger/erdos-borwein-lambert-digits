import LambertDigits.FieldSpectrum
import LambertDigits.NumberFields.Binary.GroupResonance
import LambertDigits.NumberFields.Binary.GroupEvenIdentity

/-! # The complete binary spectrum with its literal polynomial clauses -/
noncomputable section
open Finset LambertDigits.NumberFields.Binary
open scoped Classical
namespace LambertDigits.NumberFields.Words
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable [Nonempty X] [MulAction.IsPretransitive G X] [FaithfulSMul G X]
variable (d : BinaryActionData G X)

/-- `lem:fields-spectrum`: the maximal exponent has the single identity mass. -/
theorem exponentDistribution_top :
    d.exponentDistribution ⟨d.m, Nat.lt_succ_self _⟩ = 1 / Fintype.card G := by
  have hf : (univ.filter (fun σ : G =>
      d.exponentIndex σ = ⟨d.m, Nat.lt_succ_self _⟩)) = {1} := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      exact (d.exponent_eq_m_iff σ).mp (congrArg Fin.val h)
    · rintro rfl
      rfl
  simp only [BinaryActionData.exponentDistribution, hf, card_singleton, Nat.cast_one]

/-- `lem:fields-spectrum`: minus one is the only possible circle zero. -/
theorem phasePolynomial_zero_phase (hX : 2 ≤ Fintype.card X)
    (θ : ℝ) (hz : d.phasePolynomial θ = 0) : LambertDigits.Collision.ePhase θ = -1 := by
  rcases ePhase_half_integer (d.phasePolynomial_eq_zero_implies_half_integer hX θ hz)
    with hpos | hneg
  · have hone : d.phasePolynomial θ = 1 := by
      simp only [BinaryActionData.phasePolynomial, ePhase_nat_mul_right,
        hpos, one_pow, mul_one, ← Complex.ofReal_sum, d.distribution_total,
        Complex.ofReal_one]
    exact False.elim (zero_ne_one (hz.symm.trans hone))
  · exact hneg

/-- `lem:fields-spectrum`: the stored phase loss is the printed real part. -/
theorem phaseLoss_eq_one_sub_real (θ : ℝ) :
    d.phaseLoss θ = 1 - (d.phasePolynomial θ).re := by
  have hp : (d.phasePolynomial θ).re = ∑ j : Fin (d.m + 1),
      d.exponentDistribution j * Real.cos (2 * Real.pi * (j.val : ℝ) * θ) := by
    simp only [BinaryActionData.phasePolynomial, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      LambertDigits.Collision.ePhase, Complex.exp_ofReal_mul_I_re]
    apply sum_congr rfl
    intro j _
    congr 2
    ring
  rw [hp, ← d.distribution_total, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- `lem:fields-spectrum`: all clauses refer to the same actual finite action. -/
theorem binary_field_spectrum_complete (hX : 2 ≤ Fintype.card X) :
    0 < d.exponentDistribution 0 ∧
    d.exponentDistribution ⟨d.m, Nat.lt_succ_self _⟩ = 1 / Fintype.card G ∧
    (∀ θ : ℝ, d.phasePolynomial θ = 0 → LambertDigits.Collision.ePhase θ = -1) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ δ θ : ℝ, 0 ≤ δ →
      LambertDigits.Collision.distanceOfIntegers δ ((d.gcd : ℝ) * θ) →
        c * δ ^ 2 ≤ 1 - (d.phasePolynomial θ).re) ∧
    (d.parityMean = 0 → d.gcd = 1 ∧ Even d.m) ∧
    (d.CaseI ∨ d.CaseII ∨ d.CaseIII ∨ d.CaseIV) ∧
    ((d.CaseI → ¬ d.CaseII ∧ ¬ d.CaseIII ∧ ¬ d.CaseIV) ∧
      (d.CaseII → ¬ d.CaseIII ∧ ¬ d.CaseIV) ∧
      (d.CaseIII → ¬ d.CaseIV)) ∧
    (d.CaseIII ↔ 2 ≤ d.gcd) ∧
    (∀ θ : ℝ, d.IsResonant θ ↔
      (∃ k : ℤ, (d.gcd : ℝ) * θ = k) ∨
        (d.IsNontrivialParityCharacter ∧ ∃ k : ℤ, 2 * θ = k)) ∧
    (d.CaseII → ∃ χ : G →* ℂ, (∀ σ, χ σ = (d.paritySign σ : ℂ)) ∧
      MulAction.IsPretransitive χ.ker X ∧
      (∀ σ, σ ∉ χ.ker → d.exponent σ = 1) ∧
      (∀ σ, σ ∈ χ.ker → Even (d.exponent σ))) := by
  refine ⟨d.zero_mass_pos hX, exponentDistribution_top d,
    phasePolynomial_zero_phase d hX, ?_, ?_, d.cases_exhaustive,
    d.cases_pairwise_disjoint, d.caseIII_iff, d.isResonant_iff hX,
    LambertDigits.binary_parity_kernel_structure d⟩
  · obtain ⟨c, hc, hbound⟩ := d.phaseLoss_quadratic
    refine ⟨c, hc, fun δ θ hδ hgap => ?_⟩
    rw [← phaseLoss_eq_one_sub_real]
    exact hbound δ θ hδ hgap
  · intro h
    exact ⟨d.gcd_eq_one_of_balanced h, d.m_even_of_balanced hX h⟩

#print axioms exponentDistribution_top
#print axioms phasePolynomial_zero_phase
#print axioms phaseLoss_eq_one_sub_real
#print axioms binary_field_spectrum_complete
end LambertDigits.NumberFields.Words
