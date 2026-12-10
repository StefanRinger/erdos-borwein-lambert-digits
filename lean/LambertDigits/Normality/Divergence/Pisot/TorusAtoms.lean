import LambertDigits.Normality.Divergence.Pisot.TorusSelection

/-!
# Actual coarse torus atoms in the full signed Poisson field

The full raw record fixes every count outside the selected forward charts.
The existing finite pivot count is read losslessly through the forward
projection. Its invariance on raw fibers and its atom law are proved here;
the unbounded raw records are marginalized out exactly.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence.Exponential
open scoped Classical Topology

namespace LambertDigits.Normality.Divergence.Pisot

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
variable {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
variable (G : CubeExchangeGeometry A β v J hJ)
variable {I : Type} [Fintype I] [DecidableEq I]

def actualFullRawProtocol (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (embedding : C.ReadOffset Y ↪ I) :=
  rawCellProtocol (C.ActualCellSites Y s w angle vbar L0)
    (fun t => embedding (C.actualCellLocation Y s w angle vbar L0 t))
    (fun c u => siteOffset angle vbar (u.val : ℕ))

def actualFullCubeWords (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 : ℕ) (hH : 0 < poissonCellHeight (C.mean Y))
    (embedding : C.ReadOffset Y ↪ I) (θpart : Fin q → ℝ)
    (outerPoint : ExcludedExponents (cellSiteMask (C.ActualCellSites Y s w angle vbar L0)
      (fun t => embedding (C.actualCellLocation Y s w angle vbar L0 t))) →
        C.Dilation Y → Fin q → ℝ) (x : I → ℕ) :
    C.Dilation Y → Fin (C.L Y) → Fin q → Fin J :=
  cellCubeWords (liftCellReadGeometry
    (C.actualCellReadGeometry Y s w angle vbar L0 hH) embedding)
    A v J hJ θpart (C.L Y) a β (C.coefficient Y s w) outerPoint x

/-- Paper: thm:J (Theorem 7.1), Appendix:atom: the full signed torus atom.
-/
theorem actual_full_raw_cube_atom_of_chain
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (embedding : C.ReadOffset Y ↪ I)
    (x₀ : I → ℕ) (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hβ : 0 < β)
    (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hlog : Real.log a * angle = Real.log β)
    (hμ : 36 ≤ C.mean Y) (hH : 0 < poissonCellHeight (C.mean Y))
    (hL : 1 ≤ C.L Y) (hθ : 0 < C.theta Y)
    (K : ActualCubeAtomChain C G Y s w angle hangle vbar L0 k τ
      (fun i => x₀ (embedding i)) ktype c₀ ha hk hc₀ htype)
    (θpart : Fin q → ℝ)
    (outerPoint : ExcludedExponents (cellSiteMask (C.ActualCellSites Y s w angle vbar L0)
      (fun t => embedding (C.actualCellLocation Y s w angle vbar L0 t))) →
        C.Dilation Y → Fin q → ℝ)
    (word : C.Dilation Y → Fin (C.L Y) → Fin q → Fin J) :
    weightedEventMass (poissonProductWeight (fun _ : I => C.mean Y))
      {x | actualFullRawProtocol C Y s w angle vbar L0 embedding x =
        actualFullRawProtocol C Y s w angle vbar L0 embedding x₀ ∧
        actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
          Y s w angle vbar L0 hH embedding θpart outerPoint x = word} ≤
      weightedEventMass (poissonProductWeight (fun _ : I => C.mean Y))
        {x | actualFullRawProtocol C Y s w angle vbar L0 embedding x =
          actualFullRawProtocol C Y s w angle vbar L0 embedding x₀} *
        Real.exp (-C.score Y (C.actualPivotCounts Y s w angle vbar L0 k τ
          (fun i => x₀ (embedding i)))) := by
  let Read := liftCellReadGeometry (C.actualCellReadGeometry Y s w angle vbar L0 hH) embedding
  let height := C.actualCellHeight Y s w angle vbar L0 (fun i => x₀ (embedding i))
  let e := C.actualCellExponent Y s w angle vbar L0
  let j₀ := fun c : C.ActualCell Y angle =>
    cellWindowStart angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2
  let Δ := fun c : C.ActualCell Y angle =>
    cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2
  have h := cell_cube_raw_fiber_atom Read G (C.L Y) hL θpart ha hβ hk hc₀ hlog htype hμ vbar
    (fun c => gridCellLower (poissonCellHeight (C.mean Y)) c.2) e height
    (C.coefficient Y s w) (fun _ => (d.coeff 1 : ℝ))
    (fun _ => exceptional_constant_ne_zero d)
    (fun c u => (C.actualCellExponent_spec Y s w angle vbar L0 c u).1)
    outerPoint (outsideCounts (C.ActualCellSites Y s w angle vbar L0)
      (fun t => embedding (C.actualCellLocation Y s w angle vbar L0 t)) x₀) word
    K.cell K.rank K.opened K.rank_not_opened K.opened_mono K.earlier_opened
    j₀ Δ (C.actualCellExponentProfile Y s w angle vbar L0)
    (C.actualCellIndex Y s w angle hangle vbar L0)
    (C.actualCellIndex_injective Y s w angle hangle vbar L0)
    (C.actualCellIndex_spec Y s w angle hangle vbar L0)
    (C.actualCellExponentProfile_spec Y s w angle vbar L0) K.window_large
    (fun _ => (a : ℝ) ^ (-(L0 : ℝ)))
    (fun _ => Real.rpow_pos_of_pos (by linarith : 0 < (a : ℝ)) _)
    (fun c j hj => (C.actualCellMantissa_bounds Y s w angle vbar L0 ha c _).1)
    (C.actualCellIndex_in_paperCell Y s w angle hangle vbar L0)
    K.free_cards K.H K.tail K.gap K.values_le K.hidden_le K.width_le
    (C.theta Y) hθ.le K.budget_le
  rw [C.actualPivotScore_pow Y s w angle vbar L0 k τ
    (fun i => x₀ (embedding i)) hθ K.R K.length_eq] at h
  exact h

/-- Paper: thm:J (Theorem 7.1), Appendix:atom: the full signed torus atom.
-/
theorem actualPivotCounts_eq_of_fullRawProtocol
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (embedding : C.ReadOffset Y ↪ I) {x y : I → ℕ}
    (he : actualFullRawProtocol C Y s w angle vbar L0 embedding x =
      actualFullRawProtocol C Y s w angle vbar L0 embedding y) :
    C.actualPivotCounts Y s w angle vbar L0 k τ (fun i => x (embedding i)) =
      C.actualPivotCounts Y s w angle vbar L0 k τ (fun i => y (embedding i)) := by
  apply C.actualPivotCounts_eq_of_rawProtocol Y s w angle vbar L0 k τ
  exact rawCellProtocol_project_eq
    (C.actualCellLocation Y s w angle vbar L0) embedding
    (fun c u => siteOffset angle vbar (u.val : ℕ)) he

/-- Paper: thm:J (Theorem 7.1), Appendix:atom: the full signed torus atom.
-/
theorem actual_full_cube_atom_of_chains
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (hangle : 0 < angle)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (embedding : C.ReadOffset Y ↪ I)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hβ : 0 < β)
    (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hlog : Real.log a * angle = Real.log β)
    (hμ : 36 ≤ C.mean Y) (hH : 0 < poissonCellHeight (C.mean Y))
    (hL : 1 ≤ C.L Y) (hθ : 0 < C.theta Y)
    (hK : ∀ x₀ : C.Source Y, Nonempty (ActualCubeAtomChain C G Y s w angle hangle vbar L0 k τ
      x₀ ktype c₀ ha hk hc₀ htype)) (θpart : Fin q → ℝ)
    (outerPoint : ExcludedExponents (cellSiteMask (C.ActualCellSites Y s w angle vbar L0)
      (fun t => embedding (C.actualCellLocation Y s w angle vbar L0 t))) →
        C.Dilation Y → Fin q → ℝ)
    (word : C.Dilation Y → Fin (C.L Y) → Fin q → Fin J) (record : C.PivotRecord Y) :
    weightedEventMass (poissonProductWeight (fun _ : I => C.mean Y))
      {x | actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
          Y s w angle vbar L0 hH embedding θpart outerPoint x = word ∧
        C.actualPivotCounts Y s w angle vbar L0 k τ (fun i => x (embedding i)) = record} ≤
      weightedEventMass (poissonProductWeight (fun _ : I => C.mean Y))
        {x | C.actualPivotCounts Y s w angle vbar L0 k τ (fun i => x (embedding i)) = record} *
        Real.exp (-C.score Y record) := by
  apply raw_fiber_marginal_le
    (hasSum_poissonProductWeight (fun _ : I => le_trans (by norm_num : (0 : ℝ) ≤ 36) hμ)).summable
    (actualFullRawProtocol C Y s w angle vbar L0 embedding)
    (actualFullCubeWords (A := A) (β := β) (v := v) (hJ := hJ) C
      Y s w angle vbar L0 hH embedding θpart outerPoint)
    (fun x => C.actualPivotCounts Y s w angle vbar L0 k τ (fun i => x (embedding i)))
    (fun x y he => actualPivotCounts_eq_of_fullRawProtocol C Y s w angle vbar L0 k τ embedding he)
    (fun e => Real.exp (-C.score Y e)) word _ record
  intro x₀
  exact actual_full_raw_cube_atom_of_chain C G Y s w angle hangle vbar L0 k τ embedding x₀
    ktype c₀ ha hβ hk hc₀ htype hlog hμ hH hL hθ
    (Classical.choice (hK (fun i => x₀ (embedding i)))) θpart outerPoint word

end LambertDigits.Normality.Divergence.Pisot

#check LambertDigits.Normality.Divergence.Pisot.actual_full_raw_cube_atom_of_chain
#print axioms LambertDigits.Normality.Divergence.Pisot.actual_full_raw_cube_atom_of_chain

#check LambertDigits.Normality.Divergence.Pisot.actualPivotCounts_eq_of_fullRawProtocol
#print axioms LambertDigits.Normality.Divergence.Pisot.actualPivotCounts_eq_of_fullRawProtocol

#check LambertDigits.Normality.Divergence.Pisot.actual_full_cube_atom_of_chains
#print axioms LambertDigits.Normality.Divergence.Pisot.actual_full_cube_atom_of_chains
