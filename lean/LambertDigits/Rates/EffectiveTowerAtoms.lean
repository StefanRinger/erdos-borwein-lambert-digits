import LambertDigits.Resonance.Geometry.Converse.TowerAtoms
import LambertDigits.Rates.MantissaThresholdExplicit

/-! The exact finite weighted tower with an explicit mantissa threshold. -/
noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology
namespace LambertDigits.Rates.EffectiveAtoms
open LambertDigits.Resonance.Geometry.Converse
variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (A : κ → Type*) [∀c,Fintype (A c)] [∀c,DecidableEq (A c)]
/-- The complete finite word atom for the literal Poisson assignment
weights.  Mantissa counting, the exp(7) comparison and adaptedness are
proved inside the conclusion. The remaining inputs are deterministic
geometry of the displayed actual row sum and its opened card sets. -/
theorem paper_word_tower_probability_le_explicit {R : ℕ} {B : ℕ}
    (hB : 0 < B) (L : ℕ) (owner : κ → D)
    {a α ktype c₀ μ : ℝ} (ha : 1 < a) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |α - (p : ℝ) / q|)
    (hμ : 36 ≤ μ) (vbar : ℤ) (b : κ → ℝ)
    (height : TowerCard A → ℤ) (ρ : ∀ c, A c → ℝ)
    (outer γ : D → ℝ) (word : D → Fin (B ^ L))
    (cell : Fin R → κ) (rank : ∀ i, A (cell i))
    (opened : Fin R → ∀ c, Finset (A c))
    (hrank : ∀ i, rank i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j))
    (j₀ : κ → ℤ) (Δ : κ → ℕ) (e : κ → ℤ → ℤ)
    (index : ∀ c, A c → Fin (Δ c)) (hinj : ∀ c, Function.Injective (index c))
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
    (hgap : ∀ i, H i + τ i <
      1 / |γ (owner (cell i))| - (1 / (B : ℝ) ^ L) / |γ (owner (cell i))|)
    (hvalues : ∀ i u, a ^ (height ⟨cell i, rank i⟩) * ρ (cell i) u ≤ H i)
    (htail : ∀ i σ, towerHiddenValue A owner a height ρ (opened i) ⟨cell i, rank i⟩ σ ≤ τ i)
    (hwidth : ∀ i,
      ((1 / (B : ℝ) ^ L) / |γ (owner (cell i))| + τ i) / a ^ (height ⟨cell i, rank i⟩) ≤
        ρmin (cell i) * Real.log a * cellWidth ktype (Δ (cell i)))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hbudget : ∀ i, Real.exp 7 * (4 * (Δ (cell i) : ℝ) * cellWidth ktype (Δ (cell i))) /
      ((Fintype.card (A (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ θ)
    (htotal : 0 < ∑ σ : CellPermutations A,
      cellAssignmentProduct A (fun c => paperCardWeight μ α vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) :
    (∑ σ ∈ univ.filter (rowWordTarget A hB L owner a height ρ outer γ word),
      cellAssignmentProduct A (fun c => paperCardWeight μ α vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) /
      (∑ σ : CellPermutations A,
        cellAssignmentProduct A (fun c => paperCardWeight μ α vbar
          (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) ≤ θ ^ R := by
  have ha₀ : 0 < a := by linarith
  have hρ : ∀ c u, 0 ≤ ρ c u := by
    intro c u
    rw [hρeq c u]
    exact (Real.rpow_pos_of_pos ha₀ _).le
  apply target_probability_le_of_potential_places A cell rank opened hrank hmono hexposed
    (fun c => paperCardWeight μ α vbar
      (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩))
    (fun c u r => integerPoissonWeight_nonneg (by linarith) _) htotal
    (Real.exp 7) θ (Real.one_le_exp (by norm_num)) hθ
  · intro i σ
    exact fixedCardComparison_of_paper_cell hμ vbar _ _
      (opened i (cell i)) σ (rank i) (hrank i)
      (fun u _ => hcell (cell i) u) (fun r hr => hcards i r hr)
  · intro i σ
    have hc := targetPotentialPlaces_card_le_word A hB L owner ha₀ height ρ hρ outer γ word
      (opened i) (cell i) (rank i) (hrank i) σ α (e (cell i)) (j₀ (cell i))
      (index (cell i)) (hinj (cell i)) (hρeq (cell i))
      (cellWidth ktype (Δ (cell i))) (ρmin (cell i)) (H i) (τ i)
      (hγ i) (hgap i) (fun u _ => hvalues i u) (fun σ _ => htail i σ)
      (hwidth i)
      (fun u v hwidth => LambertDigits.Rates.powerMantissaCount_le_at ha hk hc₀ htype (hΔ (cell i))
        (j₀ (cell i)) (e (cell i)) (ρmin (cell i)) u v (hρmin (cell i)) (hρall (cell i)) hwidth)
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos 7).le)
      (Nat.cast_nonneg (availableLabels (opened i (cell i)) (σ (cell i))).card)
    rw [card_availableLabels] at hbound
    simpa only [card_availableLabels] using hbound.trans (hbudget i)

end LambertDigits.Rates.EffectiveAtoms
