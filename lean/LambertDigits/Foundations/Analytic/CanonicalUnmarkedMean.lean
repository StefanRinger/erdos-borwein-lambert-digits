import LambertDigits.Foundations.Analytic.CanonicalUnmarkedFields
import LambertDigits.Foundations.Analytic.OriginalPlusMean
import LambertDigits.Foundations.Analytic.OriginalMinusMean
import LambertDigits.Foundations.Analytic.TamePlusMean

/-! the original unmarked fields have canonical intensity one.
Only actualness and the already proved original-field mean limits are composed.
No coupling, model-identification, or intensity assumption remains.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:arith-merged-mean (Equation B.49), the original canonical
n+omega(n) field has full intensity one for every fixed retained fraction
and on every real cofinal source.
-/
theorem canonicalPlusOmegaMeanTendsto {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y : ℝ => (canonicalPlusOmegaField Y η).b) l (𝓝 1) :=
  plusOmegaMergedMeanTendsto hη hηhalf hl (fun Y => canonicalPlusOmegaField Y η)
    ((canonicalPlusOmegaEventuallyActual η).filter_mono hl)

/-- Paper: eq:arith-merged-mean (Equation B.49), the original canonical
n-omega(n) field has full intensity one for every fixed retained fraction
and on every real cofinal source. -/
theorem canonicalMinusOmegaMeanTendsto {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y : ℝ => (canonicalMinusOmegaField Y η).b) l (𝓝 1) :=
  minusOmegaMergedMeanTendsto hη hηhalf hl (fun Y => canonicalMinusOmegaField Y η)
    ((canonicalMinusOmegaEventuallyActual η).filter_mono hl)

/-- Paper: eq:arith-merged-mean (Equation B.49), the original canonical
tame additive plus field has full intensity one, with all source choices
discharged by the existing proved coupling construction. -/
theorem canonicalTamePlusMeanTendsto {f : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y : ℝ => (canonicalTamePlusField f C Y η).b) l (𝓝 1) :=
  tameMergedMeanTendsto hf C hC1 hC hη hηhalf hl
    (fun Y => canonicalTamePlusField f C Y η)
    ((canonicalTamePlusEventuallyActual f C η).filter_mono hl)

#print axioms canonicalPlusOmegaMeanTendsto
#print axioms canonicalMinusOmegaMeanTendsto
#print axioms canonicalTamePlusMeanTendsto
end LambertDigits.Foundations.Analytic
