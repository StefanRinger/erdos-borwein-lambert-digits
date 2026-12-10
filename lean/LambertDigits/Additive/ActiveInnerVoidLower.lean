import LambertDigits.Additive.ActiveColoredUpperIntensity
import LambertDigits.Additive.ActiveColoredExistence
import LambertDigits.Additive.ActiveRestorationLimits
import LambertDigits.Additive.ResidueMassOne

/-! # The real inner arithmetic void lower bound, with no field hypothesis -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual inner arithmetic void has its natural all-scale phase lower
bound. The genuine field, coupling, atoms, geometry, reading budget,
intensity and source-restoration hypotheses have all been discharged. -/
theorem innerVoidLowerEventually {w : ℕ → ℕ} (hw : additive w)
    (C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hCpos : 0 < C) (hCs : 1 ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2) (b : Fin g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      Real.exp (-((g : ℝ) * shiftResidueDensity w g b)) - ε ≤
        innerVoidSampleMean w Csmall g η b Y := by
  have hβ : 0 ≤ (g : ℝ) * shiftResidueDensity w g b :=
    mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hg hs b).1
  obtain ⟨δ,hδ,hkernel⟩ := coloredFieldVoidEventually hw C Csmall hC hCpos hCs hpow hdiv
    hg hη hηhalf ((g : ℝ)*shiftResidueDensity w g b) hβ (ε/2) (by linarith)
  filter_upwards [hkernel,
    coloredFieldUpperIntensityEventually hw hdiv C Csmall hC hg hs hη (by linarith) b hδ,
    coloredFieldInnerVoidEventually hw C Csmall hC hdiv hg hη hηhalf (ε/2) (by linarith),
    coloredFieldCouplingsEventually w C Csmall hC hdiv hg]
    with Y hk hu hr hK
  obtain ⟨K⟩ := hK
  let good : Fin (modulus w Y) → Prop := fun a => ¬smallSaturationFailure w Csmall g Y a.val
  have h1 := hk K good b (hu K good)
  have h2 := hr K b
  dsimp only [good] at h1
  linarith

end LambertDigits.Additive.Active
