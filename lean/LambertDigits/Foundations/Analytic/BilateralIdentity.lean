import LambertDigits.Normality.Divergence.PisotBilateral

/-! The free polynomial bilateral identity for the actual matrix series point. -/
noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Matrix
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:bilateral (Lemma A.9), the free actual bilateral
identity under absolute convergence, with the negative stable part and
its original range 0 ≤ j < m retained in bilateralFullPoint. -/
alias bilateralIdentityOfHasSum := LambertDigits.Normality.Divergence.matrix_fullPoint_quotient

/-- Paper: lem:bilateral (Lemma A.9), every integer polynomially
bounded coefficient sequence, every m ≥ 0, and any actual spectral data.
No M-star hypothesis is imposed. -/
theorem bilateralIdentity {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ}
    {β : ℝ} (hA : IsPisotMatrix A β) (D : PisotSpectralData A β)
    (v : Fin q → ℤ) (u : ℕ → ℤ)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
      ∀ n : ℕ, 0 < n → |(u n : ℝ)| ≤ C * (n : ℝ) ^ e) (m : ℕ) :
    matrixOrbit A (matrixSeriesPoint A β v u) m =
      torusQuotient (bilateralFullPoint β u (expandingPart A β v)
        (fun j => (integerMatrixEquiv A hA.det_ne_zero ^ j)
          (D.stableProjection (intVectorCast v))) m) := by
  obtain ⟨C, hC, e, hbound⟩ := hpoly
  exact LambertDigits.Normality.Divergence.matrix_fullPoint_quotient hA D v u
    (LambertDigits.Normality.Divergence.hasSum_betaSeries_of_polynomial_bound hA.1 hbound) m

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.bilateralIdentityOfHasSum
#print axioms LambertDigits.Foundations.Analytic.bilateralIdentity
