import LambertDigits.Resonance.LinearSites
import LambertDigits.MultiValue.Model.Exponential.ActualCellCoverage

/-! # The card mark as an additional deletion under the coupling -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

variable (C : ModelData d) (Y s : ℕ) (P : SelectionParameters 2) (c : C.ActualCell Y P)

def rowCard (x : C.Source Y) (j : ↥(Ioc 0 (C.J Y))) : MultiCard P.pivot :=
  cardOfCounts P.pivot (siteOffset P.angle (P.center P.pivot) (j : ℕ))
    (fun b => x (C.site Y s c.1 j, b))

def retained (z : ℕ × C.Source Y) : Finset ↥(Ioc 0 (C.J Y)) :=
  (C.actualCellMembers Y s (C.remainder Y s z.1) P c.1 c.2).filter fun j =>
    Mark (C.mean Y 0) P.L0 (rowCard C Y s P c z.2 j)

/-- The mark can be imposed before or after passing to the subtype of members. -/
theorem cellCount_eq (z : ℕ × C.Source Y) :
    cellCount C Y s (C.remainder Y s z.1) P z.2 c =
      realCellPivotCount ((retained C Y s P c z).filter (fun j =>
          IsTypicalCard P.theta (C.mean Y) P.L0 P.H (rowCard C Y s P c z.2 j)))
        (fun j => cardSize P.theta P.center (rowCard C Y s P c z.2 j))
        (gridCellLower P.H c.2) P.H P.gap P.L0 P.blocks P.threshold := by
  refine (realCellPivotCount_typical_subtype
    (C.actualCellMembers Y s (C.remainder Y s z.1) P c.1 c.2)
    (rowCard C Y s P c z.2) (eligible C Y P) (cardSize P.theta P.center)
    (gridCellLower P.H c.2) P.H P.gap P.L0 P.blocks P.threshold).trans ?_
  rw [retained, filter_filter]
  congr 1
  exact filter_congr (fun _ _ => and_comm)

private theorem coordinate_loss {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (i : ι) (hi : 0 < μ i)
    {L : ℝ} (hL : 0 < L) :
    weightedEventMass (poissonProductWeight μ)
      {x | L * Real.sqrt (μ i) < |(x i : ℝ) - μ i|} ≤ 1 / L ^ 2 := by
  have h := centeredPoissonLinearForm_chebyshev hμ (fun j => if j = i then 1 else 0)
    (mul_pos hL (Real.sqrt_pos.mpr hi))
  have he : μ i / (L ^ 2 * μ i) = 1 / L ^ 2 := by field_simp
  simpa [centeredPoissonLinearForm, ite_mul, mul_pow, Real.sq_sqrt hi.le, he] using h

/-- Only the one-coordinate Poisson marginal is needed for the additional loss. -/
theorem mark_loss (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hμ : 0 < C.mean Y 0) (hL : 0 < P.L0) (j : ↥(Ioc 0 (C.J Y))) :
    weightedEventMass (C.coupling Y s)
      {z | ¬ Mark (C.mean Y 0) P.L0 (rowCard C Y s P c z.2 j)} ≤ 1 / (P.L0 : ℝ) ^ 2 := by
  let E : Set (C.Source Y) := {x |
    (P.L0 : ℝ) * Real.sqrt (C.mean Y 0) < |(x (C.site Y s c.1 j, 0) : ℝ) - C.mean Y 0|}
  have hs := (C.coupling_hasSum Y s hQ hN).summable
  have hp := C.coupling_nonneg Y s hQ hN
  refine (weightedEventMass_mono hp hs (F := Prod.snd ⁻¹' E) ?_).trans ?_
  · intro z hz
    change (P.L0 : ℝ) * Real.sqrt (C.mean Y 0) <
      |(z.2 (C.site Y s c.1 j, 0) : ℝ) - C.mean Y 0|
    exact lt_of_not_ge (fun h => hz (fun _ => h))
  · rw [← weightedEventMass_pushforward hs Prod.snd E, funext (C.coupling_second_marginal Y s hQ hN)]
    exact coordinate_loss (fun tb : C.ReadOffset Y × Fin 2 => C.mean Y tb.2)
      (fun tb => C.mean_nonneg Y tb.2) (C.site Y s c.1 j, 0) hμ (Nat.cast_pos.mpr hL)

end LambertDigits.Resonance.Lattice.Linear
