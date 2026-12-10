import LambertDigits.Resonance.Geometry.Converse.TowerSums
import LambertDigits.Resonance.Geometry.Converse.LocalCharts

/-! # True row words restrict the same compatible pivot placements

The opened base and hidden tail below are the exact sums from LambertDigits.Resonance.Geometry.Converse.TowerSums.
The compatible placement set is the same set used by the causal chain.
-/

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (A : κ → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

def rowWordTarget {B : ℕ} (hB : 0 < B) (L : ℕ)
    (owner : κ → D) (a : ℝ) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (outer γ : D → ℝ) (word : D → Fin (B ^ L))
    (σ : CellPermutations A) : Prop :=
  ∀ d, wordCodeFin hB L (towerRowValue A owner a height ρ outer γ σ d) = word d

/-- The actual target-compatible places, on the actual global prefix,
lie in one short interval of the actual coefficients. -/
theorem targetPotentialPlaces_card_le_word
    {B : ℕ} (hB : 0 < B) (L : ℕ) (owner : κ → D)
    {a : ℝ} (ha : 0 < a) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (hρ : ∀ c u, 0 ≤ ρ c u)
    (outer γ : D → ℝ) (word : D → Fin (B ^ L))
    (opened : ∀ c, Finset (A c)) (c : κ) (r : A c) (hr : r ∉ opened c)
    (τ₀ : CellPermutations A)
    (α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ) {Δ : ℕ}
    (index : A c → Fin Δ) (hinj : Function.Injective index)
    (hρeq : ∀ u, ρ c u = placePower a α e j₀ index u)
    (δ ρmin H τ : ℝ) (hγ : γ (owner c) ≠ 0)
    (hgap : H + τ < 1 / |γ (owner c)| - (1 / (B : ℝ) ^ L) / |γ (owner c)|)
    (hvalues : ∀ u ∈ availableLabels (opened c) (τ₀ c),
      a ^ (height ⟨c, r⟩) * ρ c u ≤ H)
    (htail : ∀ σ, SameOpened A opened σ τ₀ →
      towerHiddenValue A owner a height ρ opened ⟨c, r⟩ σ ≤ τ)
    (hwidth : ((1 / (B : ℝ) ^ L) / |γ (owner c)| + τ) / a ^ (height ⟨c, r⟩) ≤
      ρmin * Real.log a * δ)
    (hcount : ∀ u v : ℝ, v - u ≤ ρmin * Real.log a * δ →
      powerMantissaCount a α e j₀ Δ u v ≤ 4 * (Δ : ℝ) * δ) :
    ((targetPotentialPlaces A opened c r
      (rowWordTarget A hB L owner a height ρ outer γ word) τ₀).card : ℝ) ≤
        4 * (Δ : ℝ) * δ := by
  let current : TowerCard A := ⟨c, r⟩
  let target := rowWordTarget A hB L owner a height ρ outer γ word
  let P : CellPermutations A → Prop := fun σ => SameOpened A opened σ τ₀ ∧ target σ
  have hscale : 0 < a ^ (height current) := zpow_pos ha _
  have hpre (σ : CellPermutations A) (hσ : SameOpened A opened σ τ₀) :
      σ c ∈ prefixPerms (opened c) (τ₀ c) :=
    (mem_prefixPerms _ _ _).mpr (fun u hu => hσ c u hu)
  obtain ⟨u, hu⟩ := scaled_word_tower_pivot_in_one_interval hB L (word (owner c)) hγ P
    (fun σ => towerCardTerm A a height ρ σ current)
    (towerHiddenValue A owner a height ρ opened current)
    (towerOpenedValue A owner a height ρ outer opened τ₀ (owner c)) H τ hgap
    (by
      intro σ hσ
      exact ⟨towerCardTerm_nonneg A ha height ρ hρ σ current,
        hvalues _ (rank_mem_available hr (hpre σ hσ.1))⟩)
    (by
      intro σ hσ
      exact ⟨towerHiddenValue_nonneg A owner ha height ρ hρ opened current σ,
        htail σ hσ.1⟩)
    (by
      intro σ hσ
      rw [← towerRowValue_eq_open_pivot_hidden A owner a height ρ outer γ opened current hr hσ.1]
      exact hσ.2 (owner c))
  let v : ℝ := u + ((1 / (B : ℝ) ^ L) / |γ (owner c)| + τ)
  let places := targetPotentialPlaces A opened c r target τ₀
  let intervalPlaces := (univ : Finset (A c)).filter (fun x =>
    u / a ^ (height current) ≤ placePower a α e j₀ index x ∧
      placePower a α e j₀ index x ≤ v / a ^ (height current))
  have hsub : places ⊆ intervalPlaces := by
    intro x hx
    obtain ⟨σ, hσ, ht, heq⟩ := (mem_filter.mp hx).2
    obtain ⟨hlo, hhi⟩ := hu σ ⟨hσ, ht⟩
    change u ≤ a ^ (height current) * ρ c (σ c r) at hlo
    change a ^ (height current) * ρ c (σ c r) ≤ v at hhi
    rw [heq, hρeq] at hlo hhi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact (div_le_iff₀ hscale).mpr (by nlinarith)
    · exact (le_div_iff₀ hscale).mpr (by nlinarith)
  have hcard : (places.card : ℝ) ≤ intervalPlaces.card := by exact_mod_cast card_le_card hsub
  have hwidth' : v / a ^ (height current) - u / a ^ (height current) ≤
      ρmin * Real.log a * δ := by
    have he : v / a ^ (height current) - u / a ^ (height current) =
        ((1 / (B : ℝ) ^ L) / |γ (owner c)| + τ) / a ^ (height current) := by
      dsimp only [v]
      ring
    rw [he]
    exact hwidth
  exact hcard.trans ((card_placePower_interval_le a α e j₀ index hinj _ _).trans
    (hcount _ _ hwidth'))

/-- A single threshold works for every cell interval, integer exponent
profile and positive coefficient lower bound. -/
def mantissaThreshold {a α κ c₀ : ℝ}
    (ha : 1 < a) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|) : ℕ :=
  Classical.choose (eventually_atTop.mp (power_bound_for_card_atoms ha hκ hc₀ htype))

theorem powerMantissaCount_le_of_threshold {a α κ c₀ : ℝ}
    (ha : 1 < a) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|)
    {Δ : ℕ} (hΔ : mantissaThreshold ha hκ hc₀ htype ≤ Δ)
    (j₀ : ℤ) (e : ℤ → ℤ) (ρmin : ℝ) (hρ : 0 < ρmin)
    (hvalues : ∀ h ∈ range Δ, ρmin ≤ powerMantissaValue a α e (j₀ + (h : ℤ)))
    (u v : ℝ) (hwidth : v - u ≤ ρmin * Real.log a * cellWidth κ Δ) :
    powerMantissaCount a α e j₀ Δ u v ≤ 4 * (Δ : ℝ) * cellWidth κ Δ := by
  exact (Classical.choose_spec
    (eventually_atTop.mp (power_bound_for_card_atoms ha hκ hc₀ htype))) Δ hΔ
      j₀ e ρmin hρ hvalues u v hwidth

#print axioms targetPotentialPlaces_card_le_word
#print axioms powerMantissaCount_le_of_threshold

/-- The complete finite word atom for the literal Poisson assignment
weights.  Mantissa counting, the exp(7) comparison and adaptedness are
proved inside the conclusion. The remaining inputs are deterministic
geometry of the displayed actual row sum and its opened card sets. -/
theorem paper_word_tower_probability_le {R : ℕ} {B : ℕ}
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
    (hΔ : ∀ c, mantissaThreshold ha hk hc₀ htype ≤ Δ c)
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
      (powerMantissaCount_le_of_threshold ha hk hc₀ htype (hΔ (cell i))
        (j₀ (cell i)) (e (cell i)) (ρmin (cell i)) (hρmin (cell i)) (hρall (cell i)))
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos 7).le)
      (Nat.cast_nonneg (availableLabels (opened i (cell i)) (σ (cell i))).card)
    rw [card_availableLabels] at hbound
    simpa only [card_availableLabels] using hbound.trans (hbudget i)

#print axioms paper_word_tower_probability_le

end LambertDigits.Resonance.Geometry.Converse
