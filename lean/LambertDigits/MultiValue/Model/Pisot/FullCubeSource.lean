import LambertDigits.MultiValue.Model.Pisot.FullCubeAtoms
import LambertDigits.MultiValue.Model.Exponential.FullRowsIdentity

/-! # The complete multi-class Poisson source for torus cube words

All backward coordinates and other
excluded class counts remain in the physical source. The contracting
point is a function of precisely that excluded field, so it is fixed on
the same full-card fiber used by the forward exchange argument.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Pisot

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.MultiValue.Model.Exponential
open scoped BigOperators Classical

variable {rank : ℕ} {pivot : Fin rank}
variable {κ D ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {Cards : κ → Type} [∀ c, Fintype (Cards c)] [∀ c, DecidableEq (Cards c)]
variable {J : ℕ} (Read : CellReadGeometry Cards D ι J)

/-- The actual cube itinerary of the complete row value, including the
contracting point read from the true excluded class coordinates. -/
def fullCellCubeWords {q : ℕ} (Φ : Matrix (Fin q) (Fin q) ℤ)
    (v : Fin q → ℝ) (grid : ℕ) (hgrid : 0 < grid) (partition : Fin q → ℝ) (wordLength : ℕ)
    (values : Fin rank → ℝ) (β : ℝ) (coefficient : D → ↥(Ioc 0 J) → ℝ)
    (outerPoint : FullOutsideCounts (rank := rank) Cards Read.loc → D → Fin q → ℝ)
    (x : ι × Fin rank → ℕ) : D → Fin wordLength → Fin q → Fin grid :=
  fun d => cubeItinerary Φ grid hgrid partition (torusQuotient
    (outerPoint (outsideCounts (fun c => Cards c × Fin rank) (fullCellLoc Cards Read.loc) x) d +
      fullActualRowValue Read values β coefficient x d • v)) wordLength 0

/-- the full physical source has precisely the torus
tower observable on every nonzero assignment. The excluded vector,
including every backward class count, stays fixed on this fiber.
-/
theorem fullCellCubeWords_eq_realTower_on_support
    {q : ℕ} (Φ : Matrix (Fin q) (Fin q) ℤ) (v : Fin q → ℝ)
    (grid : ℕ) (hgrid : 0 < grid) (partition : Fin q → ℝ) (wordLength : ℕ)
    {values theta mean : Fin rank → ℝ} {β angle : ℝ}
    (hvalues : ∀ b, 0 < values b) (hβ : 0 < β)
    (htheta : theta pivot = 1)
    (hlog : ∀ b, Real.log (values pivot) * theta b = Real.log (values b))
    (hbaseLog : Real.log (values pivot) * angle = Real.log β)
    (center : Fin rank → ℤ) (exponent : ∀ c, Cards c → Fin rank → ℤ)
    (cards : ∀ c, Cards c → MultiCard pivot)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u, coefficient (Read.owner c) (Read.jmap c u) =
      γ (Read.owner c) * ∏ b : Fin rank, values b ^ exponent c u b)
    (outerPoint : FullOutsideCounts (rank := rank) Cards Read.loc → D → Fin q → ℝ)
    (outside : FullOutsideCounts (rank := rank) Cards Read.loc) (σ : CellPermutations Cards)
    (hweight : fullCellAssignmentProduct Cards mean (fullCountOffset Read angle center pivot) cards σ ≠ 0) :
    fullCellCubeWords Read Φ v grid hgrid partition wordLength values β coefficient outerPoint
      (fullCellInsert Cards Read.loc Read.loc_injective
        (fullCountOffset Read angle center pivot) cards outside σ) =
      fun d => cubeItinerary Φ grid hgrid partition (torusQuotient
        (outerPoint outside d +
          realTowerRowValue Cards Read.owner (values pivot)
            (fun v => cardSize theta center (cards v.1 v.2))
            (fullMemberMantissa Read (values pivot) angle theta exponent center)
            (fullNormalizedOuter Read values β coefficient outside γ) γ σ d • v)) wordLength 0 := by
  funext d
  have hout : outsideCounts (fun c => Cards c × Fin rank) (fullCellLoc Cards Read.loc)
      (fullCellInsert Cards Read.loc Read.loc_injective
        (fullCountOffset Read angle center pivot) cards outside σ) = outside :=
    insertCellCounts_outside _ _ (fullCellLoc_injective Cards Read.loc Read.loc_injective) _ outside
  dsimp only [fullCellCubeWords]
  rw [hout, fullActualRowValue_eq_realTower_on_support Read hvalues hβ htheta hlog hbaseLog
    center exponent cards coefficient γ hcoefficient outside σ hweight d (hγ d)]

/-- a finite full-card cube atom transports to the
literal multi-class source fiber. The support identity and constancy of
the exterior point have already been proved above.
-/
theorem full_cube_fiber_joint_le_of_tower_bound
    {q : ℕ} (Φ : Matrix (Fin q) (Fin q) ℤ) (v : Fin q → ℝ)
    (grid : ℕ) (hgrid : 0 < grid) (partition : Fin q → ℝ) (wordLength : ℕ)
    {values theta mean : Fin rank → ℝ} {β angle : ℝ}
    (hvalues : ∀ b, 0 < values b) (hmean : ∀ b, 0 ≤ mean b) (hβ : 0 < β)
    (htheta : theta pivot = 1)
    (hlog : ∀ b, Real.log (values pivot) * theta b = Real.log (values b))
    (hbaseLog : Real.log (values pivot) * angle = Real.log β)
    (center : Fin rank → ℤ) (exponent : ∀ c, Cards c → Fin rank → ℤ)
    (cards : ∀ c, Cards c → MultiCard pivot)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u, coefficient (Read.owner c) (Read.jmap c u) =
      γ (Read.owner c) * ∏ b : Fin rank, values b ^ exponent c u b)
    (outerPoint : FullOutsideCounts (rank := rank) Cards Read.loc → D → Fin q → ℝ)
    (outside : FullOutsideCounts (rank := rank) Cards Read.loc)
    (word : D → Fin wordLength → Fin q → Fin grid) (cap : ℝ)
    (hfinite : 0 < ∑ σ : CellPermutations Cards,
        fullCellAssignmentProduct Cards mean (fullCountOffset Read angle center pivot) cards σ →
      (∑ σ ∈ univ.filter (realRowCubeTarget Cards Φ v grid hgrid partition wordLength
        Read.owner (values pivot) (fun v => cardSize theta center (cards v.1 v.2))
        (fullMemberMantissa Read (values pivot) angle theta exponent center)
        (fullNormalizedOuter Read values β coefficient outside γ) γ (outerPoint outside) word),
        fullCellAssignmentProduct Cards mean (fullCountOffset Read angle center pivot) cards σ) /
        (∑ σ : CellPermutations Cards,
          fullCellAssignmentProduct Cards mean (fullCountOffset Read angle center pivot) cards σ) ≤ cap) :
    weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
      {x | x ∈ fullCardFiber Cards Read.loc (fullCountOffset Read angle center pivot) cards outside ∧
        fullCellCubeWords Read Φ v grid hgrid partition wordLength values β coefficient outerPoint x = word} ≤
      weightedEventMass (poissonProductWeight (fun tb : ι × Fin rank => mean tb.2))
        (fullCardFiber Cards Read.loc (fullCountOffset Read angle center pivot) cards outside) * cap := by
  let towerCode := fun σ d => cubeItinerary Φ grid hgrid partition (torusQuotient
    (outerPoint outside d +
      realTowerRowValue Cards Read.owner (values pivot)
        (fun v => cardSize theta center (cards v.1 v.2))
        (fullMemberMantissa Read (values pivot) angle theta exponent center)
        (fullNormalizedOuter Read values β coefficient outside γ) γ σ d • v)) wordLength 0
  apply fullCardFiber_joint_le_of_supported_probability Cards hmean Read.loc Read.loc_injective
    (fullCountOffset Read angle center pivot) cards outside
    (fullCellCubeWords Read Φ v grid hgrid partition wordLength values β coefficient outerPoint)
    towerCode
    (fun σ hσ => fullCellCubeWords_eq_realTower_on_support Read Φ v grid hgrid partition wordLength
      hvalues hβ htheta hlog hbaseLog center exponent cards coefficient γ hγ hcoefficient
      outerPoint outside σ hσ) word cap
  intro ht
  have htarget : univ.filter (fun σ => towerCode σ = word) =
      univ.filter (realRowCubeTarget Cards Φ v grid hgrid partition wordLength
        Read.owner (values pivot) (fun v => cardSize theta center (cards v.1 v.2))
        (fullMemberMantissa Read (values pivot) angle theta exponent center)
        (fullNormalizedOuter Read values β coefficient outside γ) γ (outerPoint outside) word) := by
    apply filter_congr
    intro σ _
    exact funext_iff
  rw [htarget]
  exact hfinite ht

#print axioms fullCellCubeWords_eq_realTower_on_support
#print axioms full_cube_fiber_joint_le_of_tower_bound

end LambertDigits.MultiValue.Model.Pisot
