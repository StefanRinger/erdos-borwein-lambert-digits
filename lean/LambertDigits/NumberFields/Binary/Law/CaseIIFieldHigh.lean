import LambertDigits.NumberFields.Binary.Distance.FieldCorrelations
import LambertDigits.NumberFields.Binary.Law.CaseIIArcBounds
import LambertDigits.NumberFields.Binary.Law.OriginalClassCorrelations
import LambertDigits.NumberFields.Binary.Distance.FieldBounds
import LambertDigits.Partial.CorrelationDecay

/-! # Closed original high arcs and pair excess in Case II

all original marks, both arcs and the real source
scales are retained. The character bound is the closed multivalue AS bound.
-/
noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology BigOperators NumberField
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- Genuine original high-frequency contribution from a proved half-integer-lattice bound. -/
theorem field_two_arc_high_of_bounds (h : HasBinaryValues K)
    (bounds : Distance.PhaseBounds (fieldExponentPrimeData K h) 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ R γ : ℕ,
      γ < (2 ^ 1) ^ R → Nat.Coprime γ 2 → ∀ u : ℝ,
      Real.sqrt X ≤ u → u ≤ X →
        ‖Law.caseIIArcHighContribution (fieldData K h) R γ X u‖ ≤ ε := by
  obtain ⟨C, a, hC, ha, hsource⟩ := field_marked_exponential K h bounds
  have hlim : Tendsto (fun X => 2 * (lambda X ^ (2 : ℕ) *
      (C * Real.exp (-(a * Real.sqrt (lambda X)))))) atTop (𝓝 0) := by
    simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, mul_zero] using
      (LambertDigits.Partial.exponentialErrorWeightedTendsto ha C).const_mul 2
  filter_upwards [hsource, lambda_tendsto.eventually_gt_atTop 0,
    eventually_H_le_two_sq, LambertDigits.Partial.shortGapRadiusEventuallyLeExponential ha,
    hlim.eventually (ge_mem_nhds hε)] with X hsourceX hl hH hshort hsmall
  intro R γ hγlt hγ u hu huX
  let E : ℝ := C * Real.exp (-(a * Real.sqrt (lambda X)))
  have hE : 0 ≤ E := mul_nonneg hC.le (Real.exp_pos _).le
  have hHrange : (H X : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    apply hH.trans
    exact (Nat.le_ceil (2 * lambda X ^ (2 : ℕ))).trans hshort
  apply (Law.caseIIArcHighContributionBound (fieldData K h) R γ hl hE ?_).trans
    ((mul_le_mul_of_nonneg_right hH hE).trans (by dsimp only [E]; nlinarith [hsmall]))
  intro θ hθ b hb
  have hθneg : distanceOfIntegers (lambda X ^ (-1 / 4 : ℝ))
      ((2 : ℝ) * (-θ)) := by
    intro j
    have hh := hθ (-j)
    simp only [Int.cast_neg] at hh
    convert hh using 1
    rw [show (2 : ℝ) * (-θ) - (j : ℝ) =
      -(θ * 2 - -(j : ℝ)) by ring, abs_neg]
  have hone : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (lambda X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hzero : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a * Real.sqrt (lambda X))).le
  have hb' := mem_Icc.mp hb
  have hbgap : |((b : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (lambda X)) := by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      using (Nat.cast_le.mpr hb'.2 : (b : ℝ) ≤ H X).trans hHrange
  have hneq : (0 : ℤ) ≠ (b : ℤ) := by exact_mod_cast (by omega : (0 : ℕ) ≠ b)
  rw [Law.originalPairPhaseMeanCorrelation (fieldData K h) hγlt hγ,
    norm_mul, norm_ePhase, one_mul]
  exact hsourceX (1 * R) (Law.originalClassUnit (fieldData K h) 1 R γ hγ)
    (Law.originalClassUnit (fieldData K h) 1 R γ hγ) (-θ) θ hθneg
    0 0 b 1 (by norm_num) (by simpa only [Nat.cast_one] using hone)
    hneq hzero hbgap u hu huX

/-- Case II: the actual two high arcs vanish
uniformly over the original binary unit classes and source scales.
-/
theorem field_caseII_high (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K)
    (hcase : (fieldBinaryAction K h).CaseII) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ R γ : ℕ,
      γ < (2 ^ 1) ^ R → Nat.Coprime γ 2 → ∀ u : ℝ,
      Real.sqrt X ≤ u → u ≤ X →
        ‖Law.caseIIArcHighContribution (fieldData K h) R γ X u‖ ≤ ε :=
  field_two_arc_high_of_bounds K h (fieldCaseIIBounds K h hdegree hcase) ε hε

#print axioms field_two_arc_high_of_bounds
#print axioms field_caseII_high
end LambertDigits.NumberFields.Binary
