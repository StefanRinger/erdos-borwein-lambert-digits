import LambertDigits.Foundations.Analytic.SeparatedTargetAtoms
import LambertDigits.Resonance.Geometry.Converse.RowsIdentity

/-! actual separated-target raw atoms. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Resonance.Geometry.Converse.CellReadGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {κ D ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {A : κ → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
variable {J : ℕ} (G : CellReadGeometry A D ι J)

/-- Paper: X:atom, the original full Poisson raw-fiber bound for arbitrary separated target sets and a real target base B>0.
-/
theorem realBaseRowsRawFiberTargetAtom {R : ℕ} {B : ℝ}
    (hB : 0 < B)
    {a angle ktype c₀ μ : ℝ} (ha : 1 < a) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (hlog : Real.log a * angle = Real.log B)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |angle - (p : ℝ) / q|)
    (hμ : 36 ≤ μ) (vbar : ℤ) (b : κ → ℝ)
    (e q : ∀ c, A c → ℤ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) = γ (G.owner c) * a ^ e c u)
    (outside : ExcludedExponents (cellSiteMask A G.loc)) (targets : D → Set ℝ) (width gap : ℝ)
    (htargets : ∀ d, SeparatedIntervalCover (targets d) width gap)
    (cell : Fin R → κ) (rank : ∀ i, A (cell i))
    (opened : Fin R → ∀ c, Finset (A c))
    (hrank : ∀ i, rank i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j))
    (j₀ : κ → ℤ) (Δ : κ → ℕ) (profile : κ → ℤ → ℤ)
    (index : ∀ c, A c → Fin (Δ c)) (hinj : ∀ c, Function.Injective (index c))
    (hindex : ∀ c u, ((G.jmap c u : ℕ) : ℤ) = j₀ c + ((index c u : ℕ) : ℤ))
    (hprofile : ∀ c u, profile c (G.jmap c u : ℕ) = e c u - vbar)
    (hΔ : ∀ c, mantissaThreshold ha hk hc₀ htype ≤ Δ c)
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
      gap / |γ (G.owner (cell i))|)
    (hvalues : ∀ i u, a ^ q (cell i) (rank i) * G.memberMantissa a angle vbar e (cell i) u ≤ H i)
    (htail : ∀ i σ, towerHiddenValue A G.owner a (fun v => q v.1 v.2)
      (G.memberMantissa a angle vbar e) (opened i) ⟨cell i, rank i⟩ σ ≤ τ i)
    (hwidth : ∀ i,
      (width / |γ (G.owner (cell i))| + τ i) / a ^ q (cell i) (rank i) ≤
        ρmin (cell i) * Real.log a * cellWidth ktype (Δ (cell i)))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hbudget : ∀ i, Real.exp 7 * (4 * (Δ (cell i) : ℝ) * cellWidth ktype (Δ (cell i))) /
      ((Fintype.card (A (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ θ) :
    let raw := rawCellProtocol A G.loc (G.countOffset angle vbar)
    let record := ((fun c => valueMultiset (q c)), outside)
    weightedEventMass (poissonProductWeight (fun _ : ι => μ))
      {x | raw x = record ∧ ∀ d, G.actualRowValue a B coefficient x d ∈ targets d} ≤
      weightedEventMass (poissonProductWeight (fun _ : ι => μ))
        {x | raw x = record} * θ ^ R := by
  dsimp only
  let ρ := G.memberMantissa a angle vbar e
  let outer := G.normalizedOuter a B coefficient outside γ
  let height : TowerCard A → ℤ := fun v => q v.1 v.2
  let towerCode : CellPermutations A → Prop :=
    fun σ => ∀ d, towerRowValue A G.owner a height ρ outer γ σ d ∈ targets d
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
  have hb := rawHeightFiber_joint_le_of_supported_probability A (by linarith : 0 < μ)
    G.loc G.loc_injective (G.countOffset angle vbar) q outside
    (fun x => ∀ d, G.actualRowValue a B coefficient x d ∈ targets d) towerCode
    (by
      intro σ hweight
      apply propext
      apply forall_congr'
      intro d
      rw [G.actualRowValue_eq_tower_on_support (by linarith)
        hB hlog vbar e q coefficient γ hcoefficient
        outside σ hweight d (hγ d)]) True (θ ^ R) (by
      intro htotal
      have htotal' : 0 < ∑ σ : CellPermutations A,
          cellAssignmentProduct A (fun c => paperCardWeight μ angle vbar
            (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ := by
        simpa only [hw] using htotal
      have hh := separatedTowerProbabilityLe A G.owner ha hk hc₀ htype
        hμ vbar b height ρ outer γ targets width gap htargets cell rank opened hrank hmono hexposed
        j₀ Δ profile index hinj hρeq hΔ ρmin hρmin hρall hcell hcards H τ
        (fun i => hγ (G.owner (cell i))) hgap hvalues htail hwidth θ hθ hbudget htotal'
      rw [Finset.sum_filter] at hh ⊢
      simpa only [towerCode, rowSeparatedTarget, eq_iff_iff, iff_true, hw] using hh)
  simpa only [rawHeightFiber, Set.mem_setOf_eq, eq_iff_iff, iff_true] using hb

#print axioms realBaseRowsRawFiberTargetAtom
end
end LambertDigits.Foundations.Analytic
