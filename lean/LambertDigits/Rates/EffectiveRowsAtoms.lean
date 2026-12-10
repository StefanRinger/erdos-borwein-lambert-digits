import LambertDigits.Resonance.Geometry.Converse.RowsIdentity
import LambertDigits.Rates.EffectiveTowerAtoms

/-!
# Full-source atoms of the actual exponential row words

The actual sum identity, full raw-fiber law, and established finite
word-tower chain are assembled on the same member sites, heights,
weights, opened sets, and ordinary digit words. All remaining hypotheses
are the explicitly stated deterministic conditions on cell geometry,
selection, and remainder geometry.
-/

namespace LambertDigits.Rates.EffectiveAtoms.CellReadGeometry
open LambertDigits.Resonance.Geometry.Converse LambertDigits.Resonance.Geometry.Converse.CellReadGeometry

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {κ D ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {A : κ → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
variable {J : ℕ} (G : LambertDigits.Resonance.Geometry.Converse.CellReadGeometry A D ι J)

theorem actual_row_words_raw_fiber_atom_explicit {R : ℕ} {B : ℕ}
    (hB : 0 < B) (L : ℕ)
    {a angle ktype c₀ μ : ℝ} (ha : 1 < a) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (hlog : Real.log a * angle = Real.log B)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hμ : 36 ≤ μ) (vbar : ℤ) (b : κ → ℝ)
    (e q : ∀ c, A c → ℤ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) = γ (G.owner c) * a ^ e c u)
    (outside : ExcludedExponents (cellSiteMask A G.loc)) (word : D → Fin (B ^ L))
    (cell : Fin R → κ) (rank : ∀ i, A (cell i))
    (opened : Fin R → ∀ c, Finset (A c))
    (hrank : ∀ i, rank i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j))
    (j₀ : κ → ℤ) (Δ : κ → ℕ) (profile : κ → ℤ → ℤ)
    (index : ∀ c, A c → Fin (Δ c)) (hinj : ∀ c, Function.Injective (index c))
    (hindex : ∀ c u, ((G.jmap c u : ℕ) : ℤ) = j₀ c + ((index c u : ℕ) : ℤ))
    (hprofile : ∀ c u, profile c (G.jmap c u : ℕ) = e c u - vbar)
    (hΔ : ∀ c, LambertDigits.Rates.explicitMantissaThreshold ktype c₀ ≤ Δ c)
    (ρmin : κ → ℝ) (hρmin : ∀ c, 0 < ρmin c)
    (hρall : ∀ c h, h ∈ range (Δ c) →
      ρmin c ≤ powerMantissaValue a angle (profile c) (j₀ c + (h : ℤ)))
    (hcell : ∀ c u, InPaperCell angle μ (b c) (poissonCellHeight μ) vbar
      (j₀ c + ((index c u : ℕ) : ℤ)))
    (hcards : ∀ i r, r ∉ opened i (cell i) →
      b (cell i) - 2 * (poissonCellHeight μ : ℝ) ≤ (q (cell i) r : ℝ) ∧
        (q (cell i) r : ℝ) ≤ b (cell i) + (poissonCellHeight μ : ℝ))
    (H τ : Fin R → ℝ)
    (hgap : ∀ i, H i + τ i <
      1 / |γ (G.owner (cell i))| - (1 / (B : ℝ) ^ L) / |γ (G.owner (cell i))|)
    (hvalues : ∀ i u, a ^ q (cell i) (rank i) * G.memberMantissa a angle vbar e (cell i) u ≤ H i)
    (htail : ∀ i σ, towerHiddenValue A G.owner a (fun v => q v.1 v.2)
      (G.memberMantissa a angle vbar e) (opened i) ⟨cell i, rank i⟩ σ ≤ τ i)
    (hwidth : ∀ i,
      ((1 / (B : ℝ) ^ L) / |γ (G.owner (cell i))| + τ i) / a ^ q (cell i) (rank i) ≤
        ρmin (cell i) * Real.log a * cellWidth ktype (Δ (cell i)))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hbudget : ∀ i, Real.exp 7 * (4 * (Δ (cell i) : ℝ) * cellWidth ktype (Δ (cell i))) /
      ((Fintype.card (A (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ θ) :
    let raw := rawCellProtocol A G.loc (G.countOffset angle vbar)
    let record := ((fun c => valueMultiset (q c)), outside)
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | raw x = record ∧ G.actualRowCode hB L a coefficient x = word} ≤
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        {x | raw x = record} * θ ^ R := by
  dsimp only
  let ρ := G.memberMantissa a angle vbar e
  let outer := G.normalizedOuter a B coefficient outside γ
  let height : TowerCard A → ℤ := fun v => q v.1 v.2
  let towerCode : CellPermutations A → D → Fin (B ^ L) :=
    fun σ d => wordCodeFin hB L (towerRowValue A G.owner a height ρ outer γ σ d)
  have hρeq : ∀ c u, ρ c u = placePower a angle (profile c) (j₀ c) (index c) u := by
    intro c u
    dsimp only [ρ, memberMantissa, placePower, powerMantissaValue]
    rw [← hindex c u, hprofile c u]
  have hw : rawCellAssignmentProduct A μ (G.countOffset angle vbar) q =
      cellAssignmentProduct A (fun c => paperCardWeight μ angle vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) := by
    funext σ
    unfold rawCellAssignmentProduct cellAssignmentProduct paperCardWeight
    simp only [countOffset]
    simp_rw [hindex]
    rfl
  apply rawHeightFiber_joint_le_of_supported_probability A (by linarith : 0 < μ)
    G.loc G.loc_injective (G.countOffset angle vbar) q outside
    (G.actualRowCode hB L a coefficient) towerCode
    (fun σ hweight => G.actualRowCode_eq_tower_on_support (by linarith) hB hlog L
      vbar e q coefficient γ hγ hcoefficient outside σ hweight) word (θ ^ R)
  intro htotal
  have htotal' : 0 < ∑ σ : CellPermutations A,
      cellAssignmentProduct A (fun c => paperCardWeight μ angle vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ := by
    simpa only [hw] using htotal
  have h := paper_word_tower_probability_le_explicit A hB L G.owner ha hk hc₀ htype
    hμ vbar b height ρ outer γ word cell rank opened hrank hmono hexposed
    j₀ Δ profile index hinj hρeq hΔ ρmin hρmin hρall hcell hcards H τ
    (fun i => hγ (G.owner (cell i))) hgap hvalues htail hwidth θ hθ hbudget htotal'
  have htarget : univ.filter (fun σ => towerCode σ = word) =
      univ.filter (rowWordTarget A hB L G.owner a height ρ outer γ word) := by
    apply filter_congr
    intro σ hσ
    exact funext_iff
  rw [htarget, hw]
  exact h

#print axioms actual_row_words_raw_fiber_atom_explicit

end
end LambertDigits.Rates.EffectiveAtoms.CellReadGeometry
