import LambertDigits.Pairs.FixedGap.SkellamLaw

/-!
# Expectations under the actual Poisson difference

The pair expectation is regrouped by its integer difference. Absolute
summability is proved from the original pair mass, so the entire support
is retained. Envelope bounds use the genuine maximal atom p₀.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), the expectation over
the actual two-coordinate Poisson distribution. -/
def poissonDifferenceExpectation (μ : ℝ) (F : ℤ → ℂ) : ℂ :=
  ∑' nm : ℕ × ℕ, (poissonPairMass μ nm : ℂ) * F ((nm.2 : ℤ) - nm.1)

/-- Paper: app:proof-single-gap (Appendix C.2), the same expectation
written using the actual difference masses. -/
def skellamExpectation (μ : ℝ) (F : ℤ → ℂ) : ℂ :=
  ∑' j : ℤ, (skellamMass μ j : ℂ) * F j

/-- Paper: app:proof-single-gap (Appendix C.2), every bounded test is
summable under the complete pair distribution. -/
theorem poissonDifferenceExpectationSummable {μ : ℝ} (hμ : 0 ≤ μ)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    Summable (fun nm : ℕ × ℕ =>
      (poissonPairMass μ nm : ℂ) * F ((nm.2 : ℤ) - nm.1)) := by
  apply ((poissonPairMassHasSum hμ).summable.mul_right M).of_norm_bounded
  intro nm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (poissonPairMassNonnegative hμ nm)]
  exact mul_le_mul_of_nonneg_left (hF _) (poissonPairMassNonnegative hμ nm)

/-- Paper: app:proof-single-gap (Appendix C.2), exact regrouping of
the original pair expectation by its integer difference. -/
theorem poissonDifferenceExpectation_eq_skellamExpectation {μ : ℝ} (hμ : 0 ≤ μ)
    (F : ℤ → ℂ) {M : ℝ} (hF : ∀ j, ‖F j‖ ≤ M) :
    poissonDifferenceExpectation μ F = skellamExpectation μ F := by
  let d : ℕ × ℕ → ℤ := fun nm => (nm.2 : ℤ) - nm.1
  have hs := poissonDifferenceExpectationSummable hμ F hF
  have hfib : HasSum (fun j : ℤ =>
      ∑' nm : d ⁻¹' {j}, (poissonPairMass μ nm.val : ℂ) * F (d nm.val))
      (poissonDifferenceExpectation μ F) := hs.hasSum.tsum_fiberwise d
  have he (j : ℤ) :
      (∑' nm : d ⁻¹' {j}, (poissonPairMass μ nm.val : ℂ) * F (d nm.val)) =
        (skellamMass μ j : ℂ) * F j := by
    calc
      (∑' nm : d ⁻¹' {j}, (poissonPairMass μ nm.val : ℂ) * F (d nm.val)) =
          ∑' nm : d ⁻¹' {j}, (poissonPairMass μ nm.val : ℂ) * F j := by
        apply tsum_congr
        intro nm
        rw [show d nm.val = j from nm.property]
      _ = (∑' nm : d ⁻¹' {j}, (poissonPairMass μ nm.val : ℂ)) * F j := tsum_mul_right
      _ = (skellamMass μ j : ℂ) * F j := by
        rw [← Complex.ofReal_tsum]
        congr 2
        rw [tsum_subtype]
        simp only [skellamMass, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, d]
  simp_rw [he] at hfib
  exact hfib.tsum_eq.symm

/-- Paper: app:proof-single-gap (Appendix C.2), a nonnegative
summable lattice envelope has expectation at most p₀ times its lattice sum. -/
theorem skellamEnvelopeBound {μ : ℝ} (hμ : 0 ≤ μ)
    (G : ℤ → ℝ) (hG : ∀ j, 0 ≤ G j) (hs : Summable G) :
    Summable (fun j => skellamMass μ j * G j) ∧
      (∑' j, skellamMass μ j * G j) ≤ skellamMass μ 0 * ∑' j, G j := by
  have hpoint (j : ℤ) : skellamMass μ j * G j ≤ skellamMass μ 0 * G j :=
    mul_le_mul_of_nonneg_right (sub_nonneg.mp (skellamDifferenceNonnegative hμ j)) (hG j)
  have hd := hs.mul_left (skellamMass μ 0)
  have hp : Summable (fun j => skellamMass μ j * G j) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (skellamMassNonnegative hμ j) (hG j)) hpoint hd
  refine ⟨hp, ?_⟩
  exact (hp.tsum_le_tsum hpoint hd).trans_eq tsum_mul_left

/-- Paper: app:proof-single-gap (Appendix C.2), absolute summability
of a test follows from its summable lattice norm envelope. -/
theorem skellamExpectationSummable {μ : ℝ} (hμ : 0 ≤ μ)
    (F : ℤ → ℂ) (hF : Summable (fun j => ‖F j‖)) :
    Summable (fun j => (skellamMass μ j : ℂ) * F j) := by
  have hs := (skellamEnvelopeBound hμ (fun j => ‖F j‖) (fun _ => norm_nonneg _) hF).1
  apply Summable.of_norm
  convert! hs using 1
  funext j
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (skellamMassNonnegative hμ j)]

end LambertDigits.Pairs.FixedGap
