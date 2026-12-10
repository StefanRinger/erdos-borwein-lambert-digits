import LambertDigits.Normality.Divergence.Pisot.TorusAtoms
import LambertDigits.Rates.MantissaThresholdExplicit

/-! Explicit finite torus atoms for  `thm:rate-pisot`.
The causal and raw-fiber proofs are reused with the numerical mantissa
threshold, independent of the existential threshold.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Normality.Divergence.Pisot
open scoped Classical Topology
namespace LambertDigits.Pisot.Rates.ExplicitAtoms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Tower
variable {κ D : Type} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (Cards : κ → Type) [∀ c, Fintype (Cards c)] [∀ c, DecidableEq (Cards c)]
/-- `thm:rate-pisot`: the causal tower atom above an explicit threshold.
-/
theorem paper_cube_tower_probability_le {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
    (G : CubeExchangeGeometry A β v J hJ) {R : ℕ}
    (ell : ℕ) (hell : 1 ≤ ell) (θpart : Fin q → ℝ) (owner : κ → D)
    {a α ktype c₀ μ : ℝ} (ha : 1 < a) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |α - (p : ℝ) / q|)
    (hμ : 36 ≤ μ) (vbar : ℤ) (b : κ → ℝ)
    (height : TowerCard Cards → ℤ) (ρ : ∀ c, Cards c → ℝ)
    (outer γ : D → ℝ) (outerVector : D → Fin q → ℝ)
    (word : D → Fin ell → Fin q → Fin J)
    (cell : Fin R → κ) (rank : ∀ i, Cards (cell i))
    (opened : Fin R → ∀ c, Finset (Cards c))
    (hrank : ∀ i, rank i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j))
    (j₀ : κ → ℤ) (Δ : κ → ℕ) (e : κ → ℤ → ℤ)
    (index : ∀ c, Cards c → Fin (Δ c)) (hinj : ∀ c, Function.Injective (index c))
    (hρeq : ∀ c u, ρ c u = placePower a α (e c) (j₀ c) (index c) u)
    (hΔ : ∀ c, LambertDigits.Rates.explicitMantissaThreshold ktype c₀ ≤ Δ c)
    (ρmin : κ → ℝ) (hρmin : ∀ c, 0 < ρmin c)
    (hρall : ∀ c h, h ∈ range (Δ c) →
      ρmin c ≤ powerMantissaValue a α (e c) (j₀ c + (h : ℤ)))
    (hcell : ∀ c u, InPaperCell α μ (b c) (poissonCellHeight μ) vbar
      (j₀ c + ((index c u : ℕ) : ℤ)))
    (hcards : ∀ i r, r ∉ opened i (cell i) →
      b (cell i) - 2 * (poissonCellHeight μ : ℝ) ≤ (height ⟨cell i, r⟩ : ℝ) ∧
        (height ⟨cell i, r⟩ : ℝ) ≤ b (cell i) + (poissonCellHeight μ : ℝ))
    (H τ : Fin R → ℝ) (hγ : ∀ i, γ (owner (cell i)) ≠ 0)
    (hgap : ∀ i, H i + τ i < G.gap / |γ (owner (cell i))|)
    (hvalues : ∀ i u, a ^ (height ⟨cell i, rank i⟩) * ρ (cell i) u ≤ H i)
    (htail : ∀ i σ, towerHiddenValue Cards owner a height ρ (opened i) ⟨cell i, rank i⟩ σ ≤ τ i)
    (hwidth : ∀ i,
      ((G.width / β ^ ell) / |γ (owner (cell i))| + τ i) / a ^ (height ⟨cell i, rank i⟩) ≤
        ρmin (cell i) * Real.log a * cellWidth ktype (Δ (cell i)))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hbudget : ∀ i, Real.exp 7 * (4 * (Δ (cell i) : ℝ) * cellWidth ktype (Δ (cell i))) /
      ((Fintype.card (Cards (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ θ)
    (htotal : 0 < ∑ σ : CellPermutations Cards,
      cellAssignmentProduct Cards (fun c => paperCardWeight μ α vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) :
    (∑ σ ∈ univ.filter (rowCubeTarget Cards A v J hJ θpart ell owner a height ρ outer γ outerVector word),
      cellAssignmentProduct Cards (fun c => paperCardWeight μ α vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) /
      (∑ σ : CellPermutations Cards,
        cellAssignmentProduct Cards (fun c => paperCardWeight μ α vbar
          (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) ≤ θ ^ R := by
  have ha₀ : 0 < a := by linarith
  have hρ : ∀ c u, 0 ≤ ρ c u := by
    intro c u
    rw [hρeq c u]
    exact (Real.rpow_pos_of_pos ha₀ _).le
  apply target_probability_le_of_potential_places Cards cell rank opened hrank hmono hexposed
    (fun c => paperCardWeight μ α vbar
      (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩))
    (fun c u r => integerPoissonWeight_nonneg (by linarith) _) htotal
    (Real.exp 7) θ (Real.one_le_exp (by norm_num)) hθ
  · intro i σ
    exact fixedCardComparison_of_paper_cell hμ vbar _ _
      (opened i (cell i)) σ (rank i) (hrank i)
      (fun u _ => hcell (cell i) u) (fun r hr => hcards i r hr)
  · intro i σ
    have hc := targetPotentialPlaces_card_le_cube Cards G ell hell θpart owner ha₀ height ρ hρ
      outer γ outerVector word (opened i) (cell i) (rank i) (hrank i) σ α
      (e (cell i)) (j₀ (cell i)) (index (cell i)) (hinj (cell i)) (hρeq (cell i))
      (cellWidth ktype (Δ (cell i))) (ρmin (cell i)) (H i) (τ i)
      (hγ i) (hgap i) (fun u _ => hvalues i u) (fun σ _ => htail i σ)
      (hwidth i)
      (fun u v huv => LambertDigits.Rates.powerMantissaCount_le_at ha hk hc₀ htype (hΔ (cell i))
        (j₀ (cell i)) (e (cell i)) (ρmin (cell i)) u v (hρmin (cell i))
        (hρall (cell i)) huv)
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos 7).le)
      (Nat.cast_nonneg (availableLabels (opened i (cell i)) (σ (cell i))).card)
    rw [card_availableLabels] at hbound
    simpa only [card_availableLabels] using hbound.trans (hbudget i)
end Tower
section RawFiber
variable {κ D ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {Cards : κ → Type} [∀ c, Fintype (Cards c)] [∀ c, DecidableEq (Cards c)]
variable {Lprime : ℕ} (Read : CellReadGeometry Cards D ι Lprime)
/-- `thm:rate-pisot`: the full raw atom with the numerical threshold.
-/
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
    (hΔ : ∀ c, LambertDigits.Rates.explicitMantissaThreshold ktype c₀ ≤ Δ c)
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
end RawFiber
section Chains
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
variable {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
variable (G : CubeExchangeGeometry A β v J hJ)
variable {I : Type} [Fintype I] [DecidableEq I]
/-- `thm:rate-pisot`: finite chain data with an explicit mantissa threshold.
-/
structure ActualCubeAtomChain (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (hangle : 0 < angle) (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x₀ : C.Source Y)
    (ktype c₀ : ℝ) (ha : 1 < (a : ℝ)) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|) where
  R : ℕ
  cell : Fin R → C.ActualCell Y angle
  rank : ∀ i, C.ActualCellSites Y s w angle vbar L0 (cell i)
  opened : Fin R → ∀ c, Finset (C.ActualCellSites Y s w angle vbar L0 c)
  length_eq : R = ∑ r : C.Dilation Y, C.actualRowPivotCount Y s w angle vbar L0 k τ x₀ r
  rank_not_opened : ∀ i, rank i ∉ opened i (cell i)
  opened_mono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c
  earlier_opened : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j)
  window_large : ∀ c : C.ActualCell Y angle, LambertDigits.Rates.explicitMantissaThreshold ktype c₀ ≤
    cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2
  free_cards : ∀ i r, r ∉ opened i (cell i) →
    gridCellLower (poissonCellHeight (C.mean Y)) (cell i).2 -
        2 * (poissonCellHeight (C.mean Y) : ℝ) ≤
          (C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) r : ℝ) ∧
    (C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) r : ℝ) ≤
      gridCellLower (poissonCellHeight (C.mean Y)) (cell i).2 +
        (poissonCellHeight (C.mean Y) : ℝ)
  H : Fin R → ℝ
  tail : Fin R → ℝ
  gap : ∀ i, H i + tail i <
    G.gap / |(d.coeff 1 : ℝ)|
  values_le : ∀ i u, (a : ℝ) ^ C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) (rank i) *
    C.actualMemberMantissa Y s w angle vbar L0 (cell i) u ≤ H i
  hidden_le : ∀ i σ, towerHiddenValue (C.ActualCellSites Y s w angle vbar L0)
    Prod.fst (a : ℝ) (fun v => C.actualCellHeight Y s w angle vbar L0 x₀ v.1 v.2)
    (C.actualMemberMantissa Y s w angle vbar L0) (opened i) ⟨cell i, rank i⟩ σ ≤ tail i
  width_le : ∀ i,
    ((G.width / β ^ C.L Y) / |(d.coeff 1 : ℝ)| + tail i) /
        (a : ℝ) ^ C.actualCellHeight Y s w angle vbar L0 x₀ (cell i) (rank i) ≤
      (a : ℝ) ^ (-(L0 : ℝ)) * Real.log a * cellWidth ktype
        (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) (cell i).2)
  budget_le : ∀ i, Real.exp 7 *
    (4 * (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) (cell i).2 : ℝ) *
      cellWidth ktype (cellWindowLength angle (C.mean Y) vbar
        (poissonCellHeight (C.mean Y)) (cell i).2)) /
    ((Fintype.card (C.ActualCellSites Y s w angle vbar L0 (cell i)) -
      (opened i (cell i)).card : ℕ) : ℝ) ≤ C.theta Y

/-- `thm:rate-pisot`: full signed raw atoms from explicit chains.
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

/-- `thm:rate-pisot`: exact marginalization of the explicit raw chains.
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
end Chains
end LambertDigits.Pisot.Rates.ExplicitAtoms

#print axioms LambertDigits.Pisot.Rates.ExplicitAtoms.paper_cube_tower_probability_le

#print axioms LambertDigits.Pisot.Rates.ExplicitAtoms.cell_cube_raw_fiber_atom

#print axioms LambertDigits.Pisot.Rates.ExplicitAtoms.actual_full_raw_cube_atom_of_chain

#print axioms LambertDigits.Pisot.Rates.ExplicitAtoms.actual_full_cube_atom_of_chains
