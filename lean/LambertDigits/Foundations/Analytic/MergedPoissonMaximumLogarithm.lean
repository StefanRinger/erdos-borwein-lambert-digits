import LambertDigits.Foundations.Analytic.ActivePoissonMaximumLogarithm
import LambertDigits.Foundations.Analytic.MergedAntipinning

/-! the logarithm with the literal merged read multiplicity.
The literal fixed factor h_*=ceil(r/t) in the the corresponding statement logarithm.
-/

noncomputable section
open Filter
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: eq:arith-merged-antipin (Equation B.48), its surrounding text
log(1/(h_* eta_0))=nu/2+O_g(1), with h_*=ceil(r/t) and the true maximum. -/
theorem mergedPoissonMaximumLogarithmIsBigO {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) {r : ℕ} (hr : 0 < r) :
    (fun Y : ℝ => Real.log (1 / mergedPoissonMaximumCap d r Y) - nu Y / 2)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) :=
  activePoissonMaximumLogarithmIsBigO d.factors.κ₀_pos d.factors.active_mertens
    (Nat.ceil ((r : ℝ) / t) : ℝ) (mergedReadMultiplicityPos d hr)

#print axioms mergedPoissonMaximumLogarithmIsBigO
end LambertDigits.Foundations.Analytic
