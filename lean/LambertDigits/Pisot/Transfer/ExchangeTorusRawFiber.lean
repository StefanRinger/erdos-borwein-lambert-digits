import LambertDigits.Pisot.Transfer.ExchangeTorusChain
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RawMarginalization

/-!
# Complete raw-fiber atoms of the actual torus rows

The source is the full Poisson field on arbitrary finite read coordinates.
The external vector is a function of the counts actually excluded, so it
is fixed on the same raw fiber. In particular, it may contain all
contracting backward contributions.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Pisot.Transfer

variable {κ D ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {Cards : κ → Type} [∀ c, Fintype (Cards c)] [∀ c, DecidableEq (Cards c)]
variable {Lprime : ℕ} (Read : CellReadGeometry Cards D ι Lprime)

def cellCubeWords {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (v : Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ) (ell : ℕ)
    (a β : ℝ) (coefficient : D → ↥(Ioc 0 Lprime) → ℝ)
    (outerPoint : ExcludedExponents (cellSiteMask Cards Read.loc) → D → Fin q → ℝ)
    (x : ι → ℕ) : D → Fin ell → Fin q → Fin J :=
  fun d => cubeItinerary A J hJ θ (torusQuotient
    (outerPoint (outsideCounts Cards Read.loc x) d +
      Read.actualRowValue a β coefficient x d • v)) ell 0

/-- The whole contracting point is fixed on the same actual raw fiber. -/
theorem cellCubeWords_eq_tower_on_support {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (v : Fin q → ℝ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (ell : ℕ) {a β angle μ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hlog : Real.log a * angle = Real.log β)
    (vbar : ℤ) (e height : ∀ c, Cards c → ℤ)
    (coefficient : D → ↥(Ioc 0 Lprime) → ℝ) (γ : D → ℝ)
    (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u,
      coefficient (Read.owner c) (Read.jmap c u) = γ (Read.owner c) * a ^ e c u)
    (outerPoint : ExcludedExponents (cellSiteMask Cards Read.loc) → D → Fin q → ℝ)
    (outside : ExcludedExponents (cellSiteMask Cards Read.loc))
    (σ : CellPermutations Cards)
    (hweight : rawCellAssignmentProduct Cards μ (Read.countOffset angle vbar) height σ ≠ 0) :
    cellCubeWords Read A v J hJ θ ell a β coefficient outerPoint
      (rawCellInsert Cards Read.loc Read.loc_injective (Read.countOffset angle vbar) height outside σ) =
    (fun d => cubeItinerary A J hJ θ (torusQuotient
      (outerPoint outside d +
        towerRowValue Cards Read.owner a (fun t => height t.1 t.2)
          (Read.memberMantissa a angle vbar e)
          (Read.normalizedOuter a β coefficient outside γ) γ σ d • v)) ell 0) := by
  funext d
  have hout' : outsideCounts Cards Read.loc
      (rawCellInsert Cards Read.loc Read.loc_injective (Read.countOffset angle vbar) height outside σ) =
      outside := insertCellCounts_outside Cards Read.loc Read.loc_injective _ outside
  dsimp only [cellCubeWords]
  rw [hout', Read.actualRowValue_eq_tower_on_support ha hβ hlog vbar e height
    coefficient γ hcoefficient outside σ hweight d (hγ d)]

/-- Genuine full-source word/record atoms, including zero-mass fibers and
negative count moves of zero weight. No conditional independence premise. -/
theorem cell_cube_raw_fiber_atom {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
    (G : CubeExchangeGeometry A β v J hJ) {R : ℕ}
    (ell : ℕ) (hell : 1 ≤ ell) (θpart : Fin q → ℝ)
    {a angle ktype c₀ μ : ℝ} (ha : 1 < a) (hβ : 0 < β)
    (hk : 2 ≤ ktype) (hc₀ : 0 < c₀) (hlog : Real.log a * angle = Real.log β)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hμ : 36 ≤ μ) (vbar : ℤ) (b : κ → ℝ)
    (e height : ∀ c, Cards c → ℤ)
    (coefficient : D → ↥(Ioc 0 Lprime) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u,
      coefficient (Read.owner c) (Read.jmap c u) = γ (Read.owner c) * a ^ e c u)
    (outerPoint : ExcludedExponents (cellSiteMask Cards Read.loc) → D → Fin q → ℝ)
    (outside : ExcludedExponents (cellSiteMask Cards Read.loc))
    (word : D → Fin ell → Fin q → Fin J)
    (cell : Fin R → κ) (rank : ∀ i, Cards (cell i))
    (opened : Fin R → ∀ c, Finset (Cards c))
    (hrank : ∀ i, rank i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j))
    (j₀ : κ → ℤ) (Δ : κ → ℕ) (profile : κ → ℤ → ℤ)
    (index : ∀ c, Cards c → Fin (Δ c)) (hinj : ∀ c, Function.Injective (index c))
    (hindex : ∀ c u, ((Read.jmap c u : ℕ) : ℤ) = j₀ c + ((index c u : ℕ) : ℤ))
    (hprofile : ∀ c u, profile c (Read.jmap c u : ℕ) = e c u - vbar)
    (hΔ : ∀ c, mantissaThreshold ha hk hc₀ htype ≤ Δ c)
    (ρmin : κ → ℝ) (hρmin : ∀ c, 0 < ρmin c)
    (hρall : ∀ c h, h ∈ range (Δ c) →
      ρmin c ≤ powerMantissaValue a angle (profile c) (j₀ c + (h : ℤ)))
    (hcell : ∀ c u, InPaperCell angle μ (b c) (poissonCellHeight μ) vbar
      (j₀ c + ((index c u : ℕ) : ℤ)))
    (hcards : ∀ i r, r ∉ opened i (cell i) →
      b (cell i) - 2 * (poissonCellHeight μ : ℝ) ≤ (height (cell i) r : ℝ) ∧
        (height (cell i) r : ℝ) ≤ b (cell i) + (poissonCellHeight μ : ℝ))
    (H τ : Fin R → ℝ)
    (hgap : ∀ i, H i + τ i < G.gap / |γ (Read.owner (cell i))|)
    (hvalues : ∀ i u, a ^ height (cell i) (rank i) *
      Read.memberMantissa a angle vbar e (cell i) u ≤ H i)
    (htail : ∀ i σ, towerHiddenValue Cards Read.owner a (fun t => height t.1 t.2)
      (Read.memberMantissa a angle vbar e) (opened i) ⟨cell i, rank i⟩ σ ≤ τ i)
    (hwidth : ∀ i,
      ((G.width / β ^ ell) / |γ (Read.owner (cell i))| + τ i) / a ^ height (cell i) (rank i) ≤
        ρmin (cell i) * Real.log a * cellWidth ktype (Δ (cell i)))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hbudget : ∀ i, Real.exp 7 * (4 * (Δ (cell i) : ℝ) * cellWidth ktype (Δ (cell i))) /
      ((Fintype.card (Cards (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ θ) :
    let raw := rawCellProtocol Cards Read.loc (Read.countOffset angle vbar)
    let record := ((fun c => valueMultiset (height c)), outside)
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | raw x = record ∧ cellCubeWords Read A v J hJ θpart ell a β coefficient outerPoint x = word} ≤
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        {x | raw x = record} * θ ^ R := by
  dsimp only
  let ρ := Read.memberMantissa a angle vbar e
  let outer := Read.normalizedOuter a β coefficient outside γ
  let towerHeight : TowerCard Cards → ℤ := fun t => height t.1 t.2
  let towerCode : CellPermutations Cards → D → Fin ell → Fin q → Fin J :=
    fun σ d => cubeItinerary A J hJ θpart (torusQuotient
      (outerPoint outside d + towerRowValue Cards Read.owner a towerHeight ρ outer γ σ d • v)) ell 0
  have hρeq : ∀ c u, ρ c u = placePower a angle (profile c) (j₀ c) (index c) u := by
    intro c u
    dsimp only [ρ, CellReadGeometry.memberMantissa, placePower, powerMantissaValue]
    rw [← hindex c u, hprofile c u]
  have hw : rawCellAssignmentProduct Cards μ (Read.countOffset angle vbar) height =
      cellAssignmentProduct Cards (fun c => paperCardWeight μ angle vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => towerHeight ⟨c, r⟩)) := by
    funext σ
    unfold rawCellAssignmentProduct cellAssignmentProduct paperCardWeight
    simp only [CellReadGeometry.countOffset]
    simp_rw [hindex]
    rfl
  apply rawHeightFiber_joint_le_of_supported_probability Cards (by linarith : 0 < μ)
    Read.loc Read.loc_injective (Read.countOffset angle vbar) height outside
    (cellCubeWords Read A v J hJ θpart ell a β coefficient outerPoint) towerCode
    (fun σ hweight => cellCubeWords_eq_tower_on_support Read A v J hJ θpart ell
      (by linarith) hβ hlog vbar e height coefficient γ hγ hcoefficient outerPoint outside σ hweight)
    word (θ ^ R)
  intro htotal
  have htotal' : 0 < ∑ σ : CellPermutations Cards,
      cellAssignmentProduct Cards (fun c => paperCardWeight μ angle vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => towerHeight ⟨c, r⟩)) σ := by
    simpa only [hw] using htotal
  have h := paper_cube_tower_probability_le Cards G ell hell θpart Read.owner ha hk hc₀ htype
    hμ vbar b towerHeight ρ outer γ (outerPoint outside) word cell rank opened hrank hmono hexposed
    j₀ Δ profile index hinj hρeq hΔ ρmin hρmin hρall hcell hcards H τ
    (fun i => hγ (Read.owner (cell i))) hgap hvalues htail hwidth θ hθ hbudget htotal'
  have htarget : univ.filter (fun σ => towerCode σ = word) =
      univ.filter (rowCubeTarget Cards A v J hJ θpart ell Read.owner a towerHeight ρ
        outer γ (outerPoint outside) word) := by
    apply filter_congr
    intro σ _
    exact funext_iff
  rw [htarget, hw]
  exact h

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.cellCubeWords_eq_tower_on_support
#print axioms LambertDigits.Pisot.Transfer.cell_cube_raw_fiber_atom
