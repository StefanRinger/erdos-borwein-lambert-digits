import LambertDigits.Foundations.Analytic.RealCellProtocolAtoms
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-! Exact marginalization from the real full raw protocol to the eta
height protocol. The pivot count is the same already-defined actual P_d. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {a D L J H : ℕ} (data : MStarDataDiv a) (s : ℕ)
variable {angle μ : ℝ} {vbar : ℤ}
variable (ha : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
variable (hH : 0 < H) (hLJ : L ≤ J)
variable (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D)
variable (L0 k : ℕ) (τ : ℝ)

/-- Paper: X:atom, the complete literal vector of
Poisson counts outside the selected member sites.
-/
abbrev RealCellOutsideCountType :=
  ExcludedExponents (cellSiteMask
    (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0)
    (realCellLocation data s ha hμ hv0 hvμ hH hLJ W L0))

/-- Paper: X:atom, the actual outside-count index
retained in the second coordinate of the raw protocol.
-/
def realCellOutsideCounts (x : ↥(realCellReadWindow D J) → ℕ) :
    RealCellOutsideCountType data s ha hμ hv0 hvμ hH hLJ W L0 :=
  (realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x).2

/-- Paper: X:atom, every target chosen from the outer
vector is fixed on each actual raw fiber.
-/
theorem realCellOutsideCountsOfRawEqual {x y : ↥(realCellReadWindow D J) → ℕ}
    (h : realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x =
      realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 y) :
    realCellOutsideCounts data s ha hμ hv0 hvμ hH hLJ W L0 x =
      realCellOutsideCounts data s ha hμ hv0 hvμ hH hLJ W L0 y := congrArg Prod.snd h

/-- Paper: X:atom, exact replacement of an event
by its frozen version on the original raw fiber.
-/
theorem rawFiberEventMassCongr {Ω Ξ : Type*} (p : Ω → ℝ) (raw : Ω → Ξ)
    (x₀ : Ω) (event frozen : Ω → Prop)
    (h : ∀ x, raw x = raw x₀ → (event x ↔ frozen x)) :
    weightedEventMass p {x | raw x = raw x₀ ∧ event x} =
      weightedEventMass p {x | raw x = raw x₀ ∧ frozen x} := by
  apply congrArg (weightedEventMass p)
  ext x
  exact and_congr_right (h x)

/-- Paper: X:atom, exact removal of outside-count
conditioning while retaining the original eta and the exact sum of P_d.
-/
theorem realRawEventAtomsToHeights (event : (↥(realCellReadWindow D J) → ℕ) → Prop) (θ : ℝ)
    (hraw : ∀ x₀ : ↥(realCellReadWindow D J) → ℕ,
      weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
        {x | realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x =
          realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x₀ ∧
          event x} ≤
      weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
        {x | realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x =
          realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x₀} *
        θ ^ (∑ r : ↥(Ioc (D / 2) D),
          realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x₀ r.property))
    (η : RealCellIndex D L H angle μ → Multiset ℤ) :
    weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
      {x | event x ∧
        realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x = η} ≤
      weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
        {x | realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x = η} *
        θ ^ (∑ r : ↥(Ioc (D / 2) D),
          realHeightProtocolRowPivots data s ha hμ hv0 hvμ hH hLJ W L0 k τ η r) := by
  have hb := raw_fiber_marginal_le
    (hasSum_poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => hμ)).summable
    (realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0) event
    (realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0)
    (fun x y he => congrArg Prod.fst he)
    (fun η => θ ^ (∑ r : ↥(Ioc (D / 2) D),
      realHeightProtocolRowPivots data s ha hμ hv0 hvμ hH hLJ W L0 k τ η r)) True
    (fun x₀ => by
      simpa only [realHeightProtocolRowPivotsAt, eq_iff_iff, iff_true] using hraw x₀) η
  simpa only [eq_iff_iff, iff_true] using hb

#print axioms rawFiberEventMassCongr
#print axioms realCellOutsideCountsOfRawEqual
#print axioms realRawEventAtomsToHeights
end
end LambertDigits.Foundations.Analytic
