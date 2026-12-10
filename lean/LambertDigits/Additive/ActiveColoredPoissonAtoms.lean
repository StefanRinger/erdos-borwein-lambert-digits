import LambertDigits.Additive.ActiveColoredPoisson
import LambertDigits.Additive.SingleCellPoissonUniform
import LambertDigits.Additive.PhaseMomentClosure
import LambertDigits.Additive.PhaseAtomTruncation

/-! # Actual phase atoms after the original source collision limit

Both moments are those of the unchanged coloured field.  The uniform
conclusion retains every genuine coupling and also phases of zero rate.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine one-cell characteristic error vanishes once the actual
all-phase source collision limit is known; no moment premises remain. -/
theorem coloredFieldCharacteristicEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hlimit : Tendsto (C_f w) atTop
      (𝓝 ((g : ℝ)/2 * ∑ b : Fin g, (shiftResidueDensity w g b)^2)))
    (b : Fin g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ theta : ℝ, singleCellPoissonError
        (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b)
        ((g : ℝ)*shiftResidueDensity w g b) theta ≤ ε := by
  have hβ : 0 ≤ (g : ℝ)*shiftResidueDensity w g b :=
    mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hg hs b).1
  obtain ⟨δ,hδ,hkernel⟩ := coloredFieldSingleCellPoissonEventually hw C Csmall hC
    hCpos (by omega) hpow hdiv hg hη hηhalf
    ((g : ℝ)*shiftResidueDensity w g b) hβ ε hε
  filter_upwards [hkernel,coloredFieldPhasePoissonMomentsEventually hw hdiv C Csmall
    hC hCpos hCC hpow hg hs hη hηhalf hlimit hδ] with Y hk hm K theta
  exact hk K (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b
    (hm K b).1 (hm K b).2 theta

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every actual phase atom of the genuine field converges uniformly in all
common coupling families, including the zero-rate Poisson law. -/
theorem coloredFieldAtomEventually {w : ℕ → ℕ} (hw : additive w)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) (C Csmall : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hCC : C ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hlimit : Tendsto (C_f w) atTop
      (𝓝 ((g : ℝ)/2 * ∑ b : Fin g, (shiftResidueDensity w g b)^2)))
    (b : Fin g) (v : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      |singleCellAtomMean (coloredField w C Csmall hC hg η Y K
          (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b) v-
        phasePoissonAtom w g b v| ≤ ε := by
  let F := fun Y : ℝ => fun K : ColoredFieldCouplings w C Csmall g hC Y =>
    coloredField w C Csmall hC hg η Y K
      (fun a => ¬smallSaturationFailure w Csmall g Y a.val) b
  have hβ : 0 ≤ (g : ℝ)*shiftResidueDensity w g b :=
    mul_nonneg (Nat.cast_nonneg _) (shiftResidueDensityBounds hw hg hs b).1
  apply singleCellAtomsUniform F ((g : ℝ)*shiftResidueDensity w g b) hβ
    (phaseFieldCellCountPositiveEventually hdiv (Csmall : ℝ) hg hη (by linarith))
    _ v ε hε
  intro theta e he
  filter_upwards [coloredFieldCharacteristicEventually hw hdiv C Csmall hC hCpos hCC
    hpow hg hs hη hηhalf hlimit b e he] with Y hY K
  exact hY K theta

end LambertDigits.Additive.Active
