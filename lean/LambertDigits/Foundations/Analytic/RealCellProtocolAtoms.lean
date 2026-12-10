import LambertDigits.Foundations.Analytic.RealCellAtomSelection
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

/-- Paper: X:atom, the literal eta containing only the
actual member-cell height multisets.
-/
def realCellHeightProtocol (x : ↥(realCellReadWindow D J) → ℕ) :
    RealCellIndex D L H angle μ → Multiset ℤ :=
  fun c => valueMultiset (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 x c)

/-- Paper: X:atom, the already defined actual P_d
viewed as a function of its determining height protocol. Unattainable
protocols receive zero; the next theorem proves the exact original count.
-/
def realHeightProtocolRowPivots (η : RealCellIndex D L H angle μ → Multiset ℤ)
    (r : ↥(Ioc (D / 2) D)) : ℕ :=
  if h : ∃ x : ↥(realCellReadWindow D J) → ℕ,
      realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x = η then
    realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ h.choose r.property
  else 0

/-- Paper: X:atom, exact agreement with the real coverage
pivot count, independently of the chosen representative of eta.
-/
theorem realHeightProtocolRowPivotsAt (x : ↥(realCellReadWindow D J) → ℕ)
    (r : ↥(Ioc (D / 2) D)) :
    realHeightProtocolRowPivots data s ha hμ hv0 hvμ hH hLJ W L0 k τ
      (realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x) r =
        realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x r.property := by
  have h : ∃ y : ↥(realCellReadWindow D J) → ℕ,
      realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 y =
        realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x := ⟨x,rfl⟩
  rw [realHeightProtocolRowPivots, dif_pos h]
  exact realRowPivotCountOfHeightMultisets data s ha hμ hv0 hvμ hH hLJ W L0 k τ h.choose_spec r.property

/-- Paper: X:atom, exact removal of outside-count
conditioning while retaining the original eta and the exact sum of P_d.
-/
theorem realRawWordAtomsToHeights {B : ℕ} (hB : 0 < B) (θ : ℝ)
    (word : ↥(Ioc (D / 2) D) → Fin (B ^ L))
    (hraw : ∀ x₀ : ↥(realCellReadWindow D J) → ℕ,
      weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
        {x | realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x =
          realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x₀ ∧
          (realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).actualRowCode hB L a
            (realDecodedRowCoefficient data s W) x = word} ≤
      weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
        {x | realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x =
          realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x₀} *
        θ ^ (∑ r : ↥(Ioc (D / 2) D),
          realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x₀ r.property))
    (η : RealCellIndex D L H angle μ → Multiset ℤ) :
    weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
      {x | (realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).actualRowCode hB L a
          (realDecodedRowCoefficient data s W) x = word ∧
        realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x = η} ≤
      weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
        {x | realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0 x = η} *
        θ ^ (∑ r : ↥(Ioc (D / 2) D),
          realHeightProtocolRowPivots data s ha hμ hv0 hvμ hH hLJ W L0 k τ η r) := by
  apply raw_fiber_marginal_le (hasSum_poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => hμ)).summable
    (realRawCellProtocol data s ha hμ hv0 hvμ hH hLJ W L0)
    ((realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).actualRowCode hB L a
      (realDecodedRowCoefficient data s W))
    (realCellHeightProtocol data s ha hμ hv0 hvμ hH hLJ W L0)
    (fun x y he => congrArg Prod.fst he)
    (fun η => θ ^ (∑ r : ↥(Ioc (D / 2) D),
      realHeightProtocolRowPivots data s ha hμ hv0 hvμ hH hLJ W L0 k τ η r)) word
  intro x₀
  simpa only [realHeightProtocolRowPivotsAt] using hraw x₀

end
end LambertDigits.Foundations.Analytic
