import LambertDigits.Additive.Model.TameIntensityLowerValue

/-! the original tame additive plus-field mean on the real source.
A type-preserving wrapper around the existing full mean endpoint.
-/
noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: eq:arith-merged-mean (Equation B.49), the actual unmarked tame
plus field has intensity one on every fixed retained dilation subfamily. -/
theorem tameMergedMeanTendsto {f : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η)
      (LambertDigits.Additive.Model.TameModel.k C Y))
    (hF : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s,
        F Y = LambertDigits.Additive.Model.TameModel.modelField f C Y η
          (LambertDigits.Additive.Model.TameModel.goodClass C Y) K) :
    Tendsto (fun Y : ℝ => (F Y).b) l (𝓝 1) :=
  LambertDigits.Additive.Model.TameModel.model_intensity_tendsto hf C hC1 hC η hη hηhalf hl F hF

#print axioms tameMergedMeanTendsto
end LambertDigits.Foundations.Analytic
