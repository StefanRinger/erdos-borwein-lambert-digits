import LambertDigits.Normality.Divergence.Exponential.Model
import LambertDigits.Normality.Divergence.ModelComparison

/-!
# Literal active parameters for a shared concrete exponential model

The certificate contains only equalities of parameter functions. The actual
full-count comparison is imported from the closed divergence-class theorem.
-/

noncomputable section
open Finset Filter
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Exponential.ModelData

variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: par:orders, literal parameter identifications
    for the divergence-class construction; no estimate is assumed.
-/
structure PaperParameters (B : ℕ) : Prop where
  D_eq : C.D = d.dilationNat
  L_eq : C.L = d.wordLengthNat
  J_eq : C.J = d.truncationLengthNat B
  Q_eq : C.Q = d.modulusNat
  w_eq : C.w = fun Y : ℕ => ⌊d.activeScale (Y : ℝ) ^ (12 : ℕ)⌋₊
  z_eq : C.z = fun Y : ℕ => d.activeWindowUpper (Y : ℝ)

/-- Paper: par:orders, the carrier uses the actual sample D Y.
-/
theorem scale_eq_actual {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.scale Y = d.activeSampleSizeNat Y := by
  simp only [scale, h.D_eq, MStarDataDiv.activeSampleSizeNat,
    MStarDataDiv.dilationNat]

/-- Paper: par:orders, exact active prime-window identity.
-/
theorem primes_eq_actual {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.primes Y = d.activeWindowPrimes (Y : ℝ) := by
  unfold primes
  rw [h.w_eq, h.z_eq]
  simpa only [LambertDigits.Resonance.ZeroBlocks.activePrimeWindow] using
    (d.activeWindowPrimes_eq_filter (Y : ℝ)).symm

/-- Paper: lem:model (Lemma F.6), the true mean is the full active-window mass. -/
theorem mean_eq_actual {B : ℕ} (h : C.PaperParameters B) (Y : ℕ) :
    C.mean Y = d.activeWindowMass (Y : ℝ) := by
  simp only [mean, C.primes_eq_actual h, MStarDataDiv.activeWindowMass_eq_sum_inv]

/-- Paper: lem:model (Lemma F.6), exact reidentification of the complete
    actual count vector and reference law, at each residue. -/
theorem countTV_eq_actual {B : ℕ} (h : C.PaperParameters B) (Y s : ℕ) :
    countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s) (C.reference Y) =
      d.countModelTV B Y s := by
  unfold MStarDataDiv.countModelTV MStarDataDiv.fullCountVector
    MStarDataDiv.referenceCountLaw MStarDataDiv.countDimension
  rw [← h.D_eq, ← h.J_eq]
  rw [← C.primes_eq_actual h, ← C.mean_eq_actual h,
    ← C.scale_eq_actual h, ← congrFun h.Q_eq Y]
  rfl

/-- Paper: lem:model (Lemma F.6), the actual residue average is unchanged. -/
theorem meanTV_eq_actual {B : ℕ} (h : C.PaperParameters B) :
    C.meanTV = d.meanCountModelTV B := by
  funext Y
  simp only [meanTV, MStarDataDiv.meanCountModelTV]
  simp only [C.countTV_eq_actual h]
  rw [h.Q_eq]

/-- Paper: lem:model (Lemma F.6), uniform complete-count comparison for
    a concrete carrier with the literal new parameters. -/
theorem actual_model_bound_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (C.Q Y),
      countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val)
        (C.reference Y) ≤ 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ) := by
  filter_upwards [d.countModelTV_bound_eventually hB] with Y hBound
  intro s
  rw [C.countTV_eq_actual h]
  exact hBound ⟨s.val, by simpa only [h.Q_eq] using s.isLt⟩

/-- Paper: lem:model (Lemma F.6), the model approximation contract is
    proved from the literal parameters, without a probability assumption. -/
theorem modelApproximation_of_paperParameters {B : ℕ}
    (h : C.PaperParameters B) (hB : 2 ≤ B) : C.ModelApproximation := by
  change Tendsto C.meanTV atTop (𝓝 0)
  rw [C.meanTV_eq_actual h]
  exact d.meanCountModelTV_tendsto_zero hB

end LambertDigits.Normality.Divergence.Exponential.ModelData
