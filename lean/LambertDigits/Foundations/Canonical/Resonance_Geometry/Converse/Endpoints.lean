import LambertDigits.Foundations.Canonical.Resonance_Geometry.Assumptions
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Endpoints
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Combination
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Protocol
import LambertDigits.Resonance.Geometry.Converse.Interchange
import LambertDigits.Resonance.Geometry.Converse.PoissonCells
import LambertDigits.Resonance.Geometry.Converse.MantissasIntervals
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReadPositions
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Coefficients
import LambertDigits.Resonance.Geometry.Converse.ChartsChain
import LambertDigits.Resonance.Geometry.Converse.LocalCharts
import LambertDigits.Resonance.Geometry.Converse.PoissonMasses
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperReadPositions
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderEntropy
import LambertDigits.Resonance.Geometry.Converse.CoverageExpectation
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APMoments
import LambertDigits.Resonance.Geometry.Converse.OccupancyMoments
import LambertDigits.Resonance.Geometry.Converse.OccupancyPoisson
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APWindowMoments
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperEcap
import LambertDigits.Resonance.Geometry.Converse.TowerRemainder
import LambertDigits.Resonance.Geometry.Converse.ExponentialForm
import LambertDigits.Resonance.Geometry.Converse.CoverageLocal
import LambertDigits.Resonance.Geometry.Converse.CoverageCoupling
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.APRemainderBudget
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperData
import LambertDigits.Resonance.Geometry.Converse.TowerAtoms
import LambertDigits.Resonance.Geometry.Converse.PoissonRawFibers
import LambertDigits.Resonance.Geometry.Converse.ChartsGeometry
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomWidth
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.GainScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.BlockScales
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowCounting
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter
import LambertDigits.Resonance.Geometry.Converse.CoverageUniform
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughSupply
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.MemberFailure
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteSelection
import LambertDigits.Resonance.Geometry.Converse.GlobalTowerRemainder
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.LocalAtoms
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RowsCoupling
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomsClosure
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellCoverageMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowAssembly
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CellCoveragePaper
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CoverageRates
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CoverageError
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CoverageBound
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AssemblyMean
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ScoreClosure

/-! # Optional Section endpoints under individually named inputs

The strongest endpoint proves Section with Baker as its sole named
standard-theory premise. All actual data and paper estimates are proved.
Conditional interfaces are also provided.
Baker is used only through the proved finite-irrational-type conversion.
-/

noncomputable section
namespace LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Resonance.ZeroBlocks

theorem thm_I_data
    (hBaker : LambertDigits.Resonance.Geometry.bakerTwoLogarithms)
    {a B : ℕ} (hB : 2 ≤ B) (d : MStarData a)
    (hind : MultiplicativelyIndependent a B) (C : ExponentialData d)
    (hcoeff : LambertDigits.Resonance.Geometry.exponentialCoefficientsIdentity C)
    (hmodel : LambertDigits.Resonance.Geometry.exponentialModelApproximation C)
    (hrem : LambertDigits.Resonance.Geometry.exponentialRemainderEntropy C B)
    (hatom : LambertDigits.Resonance.Geometry.exponentialLocalAtoms C (by omega : 0 < B))
    (hcover : LambertDigits.Resonance.Geometry.exponentialChartsCoverage C B)
    (hframe : LambertDigits.Resonance.Geometry.exponentialFrameworkConditions C B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B d.coeff) := by
  have htype := finiteType_of_Baker hBaker d.two_le_a hB hind
  exact C.isNormal_of_explicit_inputs hB hcoeff hmodel hrem (hatom htype) hcover hframe

/-- Same conditional theorem for any coefficient sequence represented by d.
The positive-index equality is exactly the witness used in `IsMStar`.
No restriction on the unused value g(0) is introduced. -/
theorem thm_I
    (hBaker : LambertDigits.Resonance.Geometry.bakerTwoLogarithms)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (d : MStarData a)
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : MultiplicativelyIndependent a B) (C : ExponentialData d)
    (hcoeff : LambertDigits.Resonance.Geometry.exponentialCoefficientsIdentity C)
    (hmodel : LambertDigits.Resonance.Geometry.exponentialModelApproximation C)
    (hrem : LambertDigits.Resonance.Geometry.exponentialRemainderEntropy C B)
    (hatom : LambertDigits.Resonance.Geometry.exponentialLocalAtoms C (by omega : 0 < B))
    (hcover : LambertDigits.Resonance.Geometry.exponentialChartsCoverage C B)
    (hframe : LambertDigits.Resonance.Geometry.exponentialFrameworkConditions C B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  rw [seriesValue_congr B hg]
  exact thm_I_data hBaker hB d hind C hcoeff hmodel hrem hatom hcover hframe

#check @thm_I_data
#check @thm_I
#print axioms thm_I_data
#print axioms thm_I

/-- Stronger endpoint on the concrete finite V/Q/Ecap protocol. Four
former hypotheses (coefficient identity, full model, remainder entropy,
arithmetic/tail frame) are now discharged, at the same actual data. -/
theorem thm_i_paper_data
    (hBaker : LambertDigits.Resonance.Geometry.bakerTwoLogarithms)
    {a B : ℕ} (hB : 2 ≤ B) (d : MStarData a)
    (hind : MultiplicativelyIndependent a B)
    (theta : ℕ → ℝ) (pivot : PaperSelection d B theta)
    (htheta : LambertDigits.Resonance.Geometry.exponentialThetaRange theta)
    (hatom : LambertDigits.Resonance.Geometry.exponentialLocalAtoms (paperData d B theta pivot)
      (by omega : 0 < B))
    (hcover : LambertDigits.Resonance.Geometry.exponentialChartsCoverage (paperData d B theta pivot) B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B d.coeff) := by
  obtain ⟨hcoeff, hmodel, hrem, hframe⟩ := paperData_actual_inputs d hB theta pivot htheta
  exact thm_I_data hBaker hB d hind (paperData d B theta pivot)
    hcoeff hmodel hrem hatom hcover hframe

theorem thm_i_paper
    (hBaker : LambertDigits.Resonance.Geometry.bakerTwoLogarithms)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (d : MStarData a)
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : MultiplicativelyIndependent a B)
    (theta : ℕ → ℝ) (pivot : PaperSelection d B theta)
    (htheta : LambertDigits.Resonance.Geometry.exponentialThetaRange theta)
    (hatom : LambertDigits.Resonance.Geometry.exponentialLocalAtoms (paperData d B theta pivot)
      (by omega : 0 < B))
    (hcover : LambertDigits.Resonance.Geometry.exponentialChartsCoverage (paperData d B theta pivot) B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  rw [seriesValue_congr B hg]
  exact thm_i_paper_data hBaker hB d hind theta pivot htheta hatom hcover

#check @thm_i_paper_data
#check @thm_i_paper
#print axioms thm_i_paper_data
#print axioms thm_i_paper

/-- Intermediate generic interface with the literal local atom factor.
Its range is automatic; the final endpoint below supplies both the local
atom and global coverage proofs on the actual selected data. -/
theorem thm_i_paper_scales
    (hBaker : LambertDigits.Resonance.Geometry.bakerTwoLogarithms)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (d : MStarData a)
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hind : MultiplicativelyIndependent a B)
    (κ A : ℝ) (hκ : 0 < κ) (hA : 0 < A)
    (pivot : PaperSelection d B (ExponentialParameters.atomTheta d κ A))
    (hatom : LambertDigits.Resonance.Geometry.exponentialLocalAtoms
      (paperData d B (ExponentialParameters.atomTheta d κ A) pivot) (by omega : 0 < B))
    (hcover : LambertDigits.Resonance.Geometry.exponentialChartsCoverage
      (paperData d B (ExponentialParameters.atomTheta d κ A) pivot) B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) :=
  thm_i_paper hBaker hB d hg hind _ pivot
    (ExponentialParameters.atomTheta_between_zero_one_eventually d hκ hA) hatom hcover

#check @thm_i_paper_scales
#print axioms thm_i_paper_scales

/-- On the literal selected data even the local atom premise is closed.
Only the finite logarithmic type and the global coverage limit remain. -/
theorem thm_i_paper_atoms
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (d : MStarData a)
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (κ c₀ : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|)
    (hcover : LambertDigits.Resonance.Geometry.exponentialChartsCoverage
      (selectedPaperData d B
        (ExponentialParameters.atomTheta d κ
          (paperAtomConstant (logRatio a B) κ (paperReserveConstant (logRatio a B))))
        (logRatio a B) (ExponentialParameters.vbar d) ExponentialParameters.L0
        (ExponentialParameters.atomK d κ)
        (ExponentialParameters.reserveThreshold d (logRatio a B))) B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  rw [seriesValue_congr B hg]
  have hangle := logRatio_pos d.two_le_a hB
  have hconstant := paperAtomConstant_pos (κ := κ) hangle (paperReserveConstant_pos hangle)
  have hθ := ExponentialParameters.atomTheta_between_zero_one_eventually d
    (show 0 < κ by linarith) hconstant
  obtain ⟨hcoeff,hmodel,hrem,hframe⟩ := paperData_actual_inputs d hB _ _ hθ
  exact ExponentialData.isNormal_of_explicit_inputs _ hB hcoeff hmodel hrem
    (local_atoms_selected_paper_data d hB κ c₀ hk hc₀ htype) hcover hframe

#check @thm_i_paper_atoms
#print axioms thm_i_paper_atoms

/-- All Section paper constructions are proved. Only the explicit
finite-type inequality remains, independently of its Baker source.
-/
theorem thm_i_finite_type
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (d : MStarData a)
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (htype : HasFiniteType (logRatio a B)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  obtain ⟨κ,c₀,hk,hc₀,happrox⟩ := htype
  exact thm_i_paper_atoms hB d hg κ c₀ hk hc₀ happrox
    (charts_coverage_selected_paper_data d hB κ (by linarith))

/-- Section for the entire existing class, with Baker's two-logarithm
theorem as the sole named standard-theory input.
-/
theorem thm_i_complete
    (hBaker : LambertDigits.Resonance.Geometry.bakerTwoLogarithms)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : IsMStar a g)
    (hind : MultiplicativelyIndependent a B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) := by
  obtain ⟨d,hd⟩ := hg
  exact thm_i_finite_type hB d hd (finiteType_of_Baker hBaker d.two_le_a hB hind)

#check @thm_i_finite_type
#check @thm_i_complete
#print axioms thm_i_finite_type
#print axioms thm_i_complete

/-- Full Corollary for B >= 3: the resonance implication is closed
without Baker; the independent implication uses precisely that input.
-/
theorem corollary83_complete
    (hBaker : LambertDigits.Resonance.Geometry.bakerTwoLogarithms)
    {a B : ℕ} (hB : 3 ≤ B) {g : ℕ → ℤ} (hg : IsMStar a g) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔ MultiplicativelyIndependent a B := by
  have ha : 2 ≤ a := by obtain ⟨d,hd⟩ := hg; exact d.two_le_a
  constructor
  · intro hn u v hu hv heq
    exact (LambertDigits.Resonance.Geometry.corollary83_multiplicative_dependent ha hB hg
      ⟨u,v,by omega,by omega,heq⟩) hn
  · intro hind
    exact thm_i_complete hBaker (by omega) hg hind

#check @corollary83_complete
#print axioms corollary83_complete

end LambertDigits.Resonance.Geometry.Converse
